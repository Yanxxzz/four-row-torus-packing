import Paper.BitCover

namespace FourRow.Paper.Weighted

def includes (a m : Nat) := (a &&& m)==m
theorem includes_bit {a m} (h : includes a m) {v} (bit : m.testBit v) : a.testBit v := by
  have e := congrArg (fun n : Nat => n.testBit v) (beq_iff_eq.mp h)
  simpa [Nat.testBit_and,bit] using e

def insert (xs : List Nat) (m : Nat) := if xs.any (fun a => includes a m) then xs else m::xs
theorem insert_keeps (xs : List Nat) (m : Nat) : (∀a∈xs,a∈insert xs m) ∧ ∃a∈insert xs m,includes a m := by
  unfold insert; split
  · rename_i h; exact ⟨fun _ h => h,List.any_eq_true.mp h⟩
  · exact ⟨fun a ha => by simp [ha],m,by simp,by simp [includes]⟩

theorem fold_keeps (xs ms : List Nat) : (∀a∈xs,a∈ms.foldl insert xs) ∧
    ∀m∈ms,∃a∈ms.foldl insert xs,includes a m := by
  induction ms generalizing xs with
  | nil => simp
  | cons m ms ih =>
    obtain ⟨keep,covered⟩ := ih (insert xs m)
    refine ⟨fun a ha => keep _ ((insert_keeps xs m).1 _ ha),?_⟩
    intro k hk; rcases List.mem_cons.mp hk with rfl|mem
    · obtain ⟨a,ha,e⟩ := (insert_keeps xs k).2; exact ⟨a,keep _ ha,e⟩
    · exact covered _ mem

def reduce (os : List (Nat×Nat)) := ((os.mergeSort (fun x y => x.2≥y.2)).map Prod.fst).foldl insert []
theorem reduce_covers {os : List (Nat×Nat)} {m n : Nat} (mem : (m,n)∈os) : ∃a∈reduce os,includes a m :=
  (fold_keeps ..).2 _ (List.mem_map.mpr ⟨(m,n),(List.mergeSort_perm ..).mem_iff.mpr mem,rfl⟩)


abbrev Kind := Fin 9
abbrev Options := Kind → List Nat
def label (i : Kind) := i.val+2
def caps (gs : List Limit) (i : Kind) := (gs.lookup (label i)).getD 0
def orderedCaps (gs : List Limit) := (List.finRange 9).map (fun i => (label i,caps gs i))

def makeOptions (d : Distance) (xs : List Nat) (gs : List Limit) : Options :=
  let slack := budget (orderedCaps gs)-xs.length
  let table := List.ofFn (fun i : Kind => reduce (picks (fun u v => decide (label i<d u v))
    xs.length (caps gs i-slack) xs))
  fun i => table[i.val]'(by simp [table])

def Covers (c : Nat→Nat) (xs : List Nat) (cs : Options) := ∀i, ∃m∈cs i,∀v∈xs,c v=label i → m.testBit v

theorem initial_covers {d : Distance} {c : Nat→Nat} {xs : List Nat} (gs : List Limit)
    (pack : OnSites d c xs 2 10) (checked : capsOK d xs (orderedCaps gs)) : Covers c xs (makeOptions d xs gs) := by
  have mem (i : Kind) : (label i,caps gs i)∈orderedCaps gs := List.mem_map.mpr ⟨i,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩
  have lb : xs.length≤total c xs (orderedCaps gs) := by
    apply length_le_total; intro v hv; obtain ⟨lo,hi⟩ := pack.palette v hv
    let i : Kind := ⟨c v-2,by omega⟩
    exact List.mem_map.mpr ⟨_,mem i,by change c v-2+2=c v; omega⟩
  have bounds := capsOK_sound pack.pairs checked
  intro i
  have actual : (maskOf (xs.filter fun v => c v==label i),occ c xs (label i))∈
      picks (fun u v => decide (label i<d u v)) xs.length (caps gs i-(budget (orderedCaps gs)-xs.length)) xs := by
    apply picks_complete _ (fun v => c v==label i) _ _ _ (by omega)
    · apply pack.pairs.imp; intro u v h a b
      have l := beq_iff_eq.mp a; have r := beq_iff_eq.mp b
      exact decide_eq_true (l ▸ h (l.trans r.symm))
    · have bound := deficit (mem i) bounds
      change total c xs (orderedCaps gs)+caps gs i≤budget (orderedCaps gs)+occ c xs (label i) at bound
      change _≤occ c xs (label i); omega
  obtain ⟨a,ha,cover⟩ := reduce_covers actual
  refine ⟨a,by simpa only [makeOptions,List.getElem_ofFn] using ha,?_⟩
  intro v hv eq
  exact includes_bit cover ((maskOf_bit _ _).mpr (List.mem_filter.mpr ⟨hv,beq_iff_eq.mpr eq⟩))

inductive Tree
  | leaf (weights : Array Nat)
  | split (kind : Kind) (cell : Nat) (yes no : Tree)
  | empty
  deriving Inhabited

def restrict (cs : Options) (i : Kind) (v : Nat) (b : Bool) : Options :=
  fun j => if j=i then (cs j).filter (fun m => m.testBit v==b) else cs j
def weightedCells (xs : List Nat) (ws : Array Nat) := xs.flatMap (fun v => List.replicate (ws[v]?.getD 0) v)
def capWeight (copies : List Nat) (cs : Options) (i : Kind) := ((cs i).map fun m => copies.countP m.testBit).foldl max 0
def verify (xs : List Nat) (cs : Options) : Tree→Bool
  | .empty => (List.finRange 9).any (fun i => (cs i).isEmpty)
  | .leaf ws =>
    let ys := weightedCells xs ws
    decide (((List.finRange 9).map (capWeight ys cs)).sum < ys.length)
  | .split i v yes no => verify xs (restrict cs i v true) yes && verify xs (restrict cs i v false) no

private theorem fold_bound (base n : Nat) (ns : List Nat) (h : n∈ns) : n≤ns.foldl max base := by
  have lower (ns : List Nat) (b : Nat) : b≤ns.foldl max b := by
    induction ns generalizing b with
    | nil => exact Nat.le_refl _
    | cons x xs ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih _)
  induction ns generalizing base with
  | nil => simp at h
  | cons x ns ih => rcases List.mem_cons.mp h with rfl|mem
                    · exact Nat.le_trans (Nat.le_max_right _ _) (lower ns _)
                    · exact ih _ mem

theorem verify_excludes {xs : List Nat} {c : Nat→Nat} {cs : Options} (tree : Tree)
    (pal : ∀v∈xs,2≤c v ∧ c v≤10) (cov : Covers c xs cs) : ¬verify xs cs tree := by
  induction tree generalizing cs with
  | empty =>
    intro h; obtain ⟨i,_,em⟩ := List.any_eq_true.mp h
    obtain ⟨m,hm,_⟩ := cov i; have := List.isEmpty_iff.mp em; rw [this] at hm; simp at hm
  | leaf ws =>
    let ys := weightedCells xs ws
    let lim := (List.finRange 9).map (fun i => (label i,capWeight ys cs i))
    have physical {v} (h : v∈ys) : v∈xs := by
      obtain ⟨u,hu,rep⟩ := List.mem_flatMap.mp h
      have eq := (List.mem_replicate.mp rep).2; exact eq.symm ▸ hu
    have coversAll : ys.length≤total c ys lim := by
      apply length_le_total; intro v hv; obtain ⟨lo,hi⟩ := pal v (physical hv)
      let i : Kind := ⟨c v-2,by omega⟩
      exact List.mem_map.mpr ⟨(label i,capWeight ys cs i),List.mem_map.mpr ⟨i,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩,
        by change c v-2+2=c v; omega⟩
    have ceiling := total_le_budget (c := c) (xs := ys) lim (by
      intro g hg; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
      obtain ⟨m,hm,inc⟩ := cov i
      exact Nat.le_trans (List.countP_mono_left (fun v hv h => inc v (physical hv) (beq_iff_eq.mp h)))
        (fold_bound _ _ _ (List.mem_map.mpr ⟨m,hm,rfl⟩)))
    have e : budget lim=((List.finRange 9).map (capWeight ys cs)).sum := by simp [budget,lim,List.map_map,Function.comp_def]
    rw [e] at ceiling; intro h
    have err : ((List.finRange 9).map (capWeight ys cs)).sum<ys.length := of_decide_eq_true h
    exact Nat.not_lt_of_ge (Nat.le_trans coversAll ceiling) err
  | split i v yes no ihYes ihNo =>
    obtain ⟨m,hm,inc⟩ := cov i
    let b := m.testBit v
    have branch : Covers c xs (restrict cs i v b) := by
      intro j; by_cases eq : j=i
      · subst j; exact ⟨m,by simp [restrict,hm,b],inc⟩
      · simpa [restrict,eq] using cov j
    intro h; simp only [verify,Bool.and_eq_true] at h
    cases eb : b with
    | false => rw [eb] at branch; exact ihNo branch h.2
    | true => rw [eb] at branch; exact ihYes branch h.1

end FourRow.Paper.Weighted
