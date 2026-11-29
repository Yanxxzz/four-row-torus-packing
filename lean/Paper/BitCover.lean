import Paper.Budget

namespace FourRow.Paper

/-- A finite set is encoded by its characteristic bits. -/
def maskOf : List Nat → Nat
  | [] => 0
  | x::xs => 2^x ||| maskOf xs

theorem maskOf_bit (v : Nat) (xs : List Nat) : (maskOf xs).testBit v = true ↔ v ∈ xs := by
  induction xs with
  | nil => simp [maskOf]
  | cons a xs ih => simp only [maskOf,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,
      decide_eq_true_eq,ih,List.mem_cons]; first | rfl | exact or_congr (eq_comm) Iff.rfl

/-- Return all separated subsets above the supplied size threshold, together
    with their cardinalities. These pools are built once per search. -/
def picks (ok : Nat→Nat→Bool) : Nat → Nat → List Nat → List (Nat × Nat)
  | 0, m, _ => if m=0 then [(0,0)] else []
  | _+1, m, [] => if m=0 then [(0,0)] else []
  | n+1, m, v::vs =>
    if vs.length+1 < m then [] else
      (picks ok n (m-1) (vs.filter (ok v))).map (fun (b,k) => (2^v ||| b,k+1)) ++
      picks ok n m vs

theorem picks_complete (ok : Nat→Nat→Bool) (p : Nat→Bool) (n m : Nat) (xs : List Nat)
    (hl : xs.length≤n) (hp : xs.Pairwise (fun u v => p u → p v → ok u v))
    (hm : m≤xs.countP p) : (maskOf (xs.filter p),xs.countP p) ∈ picks ok n m xs := by
  induction n generalizing m xs with
  | zero => cases xs <;> simp_all [picks,maskOf]
  | succ n ih =>
    cases xs with
    | nil => simp_all [picks,maskOf]
    | cons v vs =>
      have lv : vs.length≤n := by simpa using hl
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp hp
      have len := List.countP_le_length (l := v::vs) (p := p)
      simp only [List.length_cons] at len
      simp only [picks,if_neg (show ¬vs.length+1<m by omega),List.mem_append]
      by_cases pv : p v
      · left
        have eq : (vs.filter (ok v)).filter p = vs.filter p := by
          rw [List.filter_filter]; apply List.filter_congr
          intro w hw; by_cases pw : p w <;> simp [pw, show p w → ok v w from head w hw pv]
        have same : (vs.filter (ok v)).countP p=vs.countP p := by
          rw [List.countP_eq_length_filter,eq,←List.countP_eq_length_filter]
        have h' := ih (m-1) (vs.filter (ok v)) (Nat.le_trans (List.length_filter_le ..) lv)
          (tail.filter _) (by rw [same]; simp [pv] at hm; omega)
        rw [eq,same] at h'
        exact List.mem_map.mpr ⟨_,h',by simp [maskOf,pv]⟩
      · right; simpa [pv] using ih m vs lv tail (by simpa [pv] using hm)

structure Pool where
  label : Nat
  cap : Nat
  options : List (Nat × Nat)
  deriving Inhabited

def pools (d : Distance) (xs : List Nat) (slack : Nat) (gs : List Limit) :=
  gs.map fun g => Pool.mk g.1 g.2 (picks (fun u v => decide (g.1<d u v)) xs.length
    (g.2-slack) xs)

def poolLimits (ps : List Pool) := ps.map (fun p => (p.label,p.cap))

def liveCap (used : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (m,n)::rest => if (used &&& m)==0 then max n (liveCap used rest) else liveCap used rest

def liveBudget (used : Nat) (ps : List Pool) := (ps.map fun p => liveCap used p.options).sum

private theorem live_bound (used m n : Nat) (os : List (Nat × Nat)) (mem : (m,n) ∈ os)
    (dis : used &&& m=0) : n≤liveCap used os := by
  induction os with
  | nil => simp at mem
  | cons a os ih =>
    obtain ⟨b,k⟩ := a; rcases List.mem_cons.mp mem with eq|ht
    · cases eq; simpa [liveCap,dis] using Nat.le_max_left n (liveCap used os)
    · have bnd := ih ht; unfold liveCap; split <;> omega

private theorem separate_color {xs : List Nat} {c : Nat→Nat} {used i : Nat}
    (h : ∀v, used.testBit v → c v≠i) : used &&& maskOf (xs.filter (fun v => c v==i))=0 := by
  apply Nat.eq_of_testBit_eq; intro v
  by_cases b : used.testBit v
  · have zero : (maskOf (xs.filter (fun w => c w==i))).testBit v=false := Bool.eq_false_iff.mpr
      fun bit => h v b (beq_iff_eq.mp (List.mem_filter.mp ((maskOf_bit _ _).mp bit)).2)
    simp [zero]
  · simp [b]

private theorem total_live (xs : List Nat) (c : Nat→Nat) (ps : List Pool) (used : Nat)
    (choices : ∀p∈ps, (maskOf (xs.filter (fun v => c v==p.label)),occ c xs p.label) ∈ p.options)
    (absent : ∀v, used.testBit v → c v ∉ ps.map Pool.label) :
    total c xs (poolLimits ps) ≤ liveBudget used ps := by
  induction ps with
  | nil => simp [total,poolLimits,liveBudget]
  | cons p ps ih =>
    have head := live_bound _ _ _ _ (choices p (by simp))
      (separate_color (fun v bit eq => absent v bit (by simp [eq])))
    have tail := ih (fun a ha => choices a (by simp [ha]))
      (fun v hv mem => absent v hv (List.mem_cons_of_mem _ mem))
    exact Nat.add_le_add head tail

/-- The masks along any successful branch are pairwise disjoint. -/
def combine : Nat → List Pool → Nat → Nat → Bool
  | s, [], _, need => decide (need≤s)
  | s, p::ps, used, need =>
    let rest := s+liveBudget used ps
    (decide (need≤rest+1) && combine (s+1) ps used need) ||
    p.options.any (fun (m,k) => decide (2≤k) && decide (k+rest≥need) && (used &&& m)==0 &&
      combine s ps (used ||| m) (need-k))

theorem combine_complete (xs : List Nat) (c : Nat→Nat) (s : Nat) (ps : List Pool)
    (used need : Nat) (nd : (ps.map Pool.label).Nodup)
    (options : ∀ p ∈ ps, (maskOf (xs.filter (fun v => c v==p.label)),occ c xs p.label) ∈ p.options)
    (bounds : ∀g ∈ poolLimits ps, occ c xs g.1≤g.2)
    (avail : ∀v, used.testBit v → c v ∉ ps.map Pool.label)
    (hn : need ≤ s+total c xs (poolLimits ps)) : combine s ps used need := by
  induction ps generalizing s used need with
  | nil => simpa [combine,poolLimits,total] using hn
  | cons p ps ih =>
    let bits := maskOf (xs.filter (fun v => c v==p.label))
    have sep : used &&& bits=0 := by
      apply Nat.eq_of_testBit_eq
      intro v
      by_cases b : used.testBit v
      · have no := avail v b
        have nv : c v≠p.label := fun eq => no (by simp [eq])
        have bit : bits.testBit v=false := Bool.eq_false_iff.mpr fun h => nv
          (beq_iff_eq.mp (List.mem_filter.mp ((maskOf_bit ..).mp h)).2)
        simp [bit]
      · simp [b]
    obtain ⟨notmem,nodup⟩ := List.nodup_cons.mp nd
    have cap := total_live xs c ps used (fun g hg => options g (by simp [hg]))
      (fun v hv mem => avail v hv (List.mem_cons_of_mem _ mem))
    change need ≤ s+(occ c xs p.label+total c xs (poolLimits ps)) at hn
    simp only [combine,Bool.or_eq_true]
    by_cases little : occ c xs p.label≤1
    · left; simp only [Bool.and_eq_true,decide_eq_true_eq]
      refine ⟨by omega,ih (s+1) used need nodup (fun g hg => options g (by simp [hg])) ?_ ?_ (by omega)⟩
      · exact fun g hg => bounds g (List.mem_cons_of_mem _ hg)
      · exact fun v hv hm => avail v hv (List.mem_cons_of_mem _ hm)
    right
    apply List.any_eq_true.mpr
    refine ⟨(bits,occ c xs p.label),options p (by simp),?_⟩
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    refine ⟨⟨⟨by omega,by omega⟩,sep⟩,ih s _ _ nodup (fun g hg => options g (by simp [hg])) ?_ ?_ (by omega)⟩
    · intro g hg; exact bounds g (List.mem_cons_of_mem _ hg)
    · intro v bit hm
      rw [Nat.testBit_or,Bool.or_eq_true] at bit
      rcases bit with old|new
      · exact avail v old (List.mem_cons_of_mem _ hm)
      · have eq := beq_iff_eq.mp (List.mem_filter.mp ((maskOf_bit _ _).mp new)).2
        exact notmem (eq ▸ hm)

theorem deficit {gs : List Limit} {g : Limit} (hg : g ∈ gs) {c : Nat→Nat} {xs : List Nat}
    (bounds : ∀ u ∈ gs, occ c xs u.1≤u.2) :
    total c xs gs + g.2 ≤ budget gs + occ c xs g.1 := by
  induction gs with
  | nil => simp at hg
  | cons u us ih =>
    have b := bounds u (by simp)
    have tail := fun a (ha : a∈us) => bounds a (by simp [ha])
    change occ c xs u.1+total c xs us + g.2 ≤ (u.2+budget us)+occ c xs g.1
    rcases List.mem_cons.mp hg with eq|mem
    · subst g; have := total_le_budget us tail; omega
    · have := ih mem tail; omega

def bitSearch (d : Distance) (s : Nat) (gs : List Limit) (xs : List Nat) :=
  if xs.length > s+budget gs then false else
    let all := pools d xs (s+budget gs-xs.length) gs
    let ordered := all.mergeSort (fun a b => a.options.length≤b.options.length)
    combine s ordered 0 xs.length

private theorem sum_perm {a b : List Nat} (h : a.Perm b) : a.sum=b.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ ha hb => exact ha.trans hb

theorem bitSearch_complete {d : Distance} (s : Nat) (gs : List Limit) (xs : List Nat) (c : Nat→Nat)
    (hp : xs.Pairwise (fun u v => c u=c v → c u<d u v)) (hd : (gs.map Prod.fst).Nodup)
    (hb : ∀g∈gs,occ c xs g.1≤g.2) (hh : xs.length≤s+total c xs gs) : bitSearch d s gs xs := by
  let all := pools d xs (s+budget gs-xs.length) gs
  let sorted := all.mergeSort (fun a b => a.options.length≤b.options.length)
  have perm : sorted.Perm all := List.mergeSort_perm ..
  have ids : poolLimits all=gs := by simp [poolLimits,all,pools,List.map_map,Function.comp_def]
  have labels : all.map Pool.label=gs.map Prod.fst := by simp [all,pools,List.map_map,Function.comp_def]
  have ord := perm.map (fun p => (p.label,p.cap))
  change (poolLimits sorted).Perm (poolLimits all) at ord; rw [ids] at ord
  have H := total_le_budget gs hb
  unfold bitSearch; rw [if_neg (by omega)]
  apply combine_complete xs c s sorted 0 xs.length
  · exact (perm.map Pool.label).nodup_iff.mpr (labels.symm ▸ hd)
  · intro p pp
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp (perm.mem_iff.mp pp)
    apply picks_complete _ (fun v => c v==g.1) _ _ _ (by omega)
    · apply hp.imp; intro u v h a b
      have l := beq_iff_eq.mp a; have r := beq_iff_eq.mp b
      exact decide_eq_true (l ▸ h (l.trans r.symm))
    · have low := deficit hg hb
      change _ ≤ occ c xs g.1; omega
  · exact fun g hg => hb g (ord.mem_iff.mp hg)
  · simp
  · have sum := sum_perm (ord.map (fun (g : Limit) => occ c xs g.1))
    change total c xs (poolLimits sorted)=total c xs gs at sum
    rwa [sum]

theorem residual_bit {d : Distance} {c : Nat→Nat} {xs : List Nat} (gs ss : List Limit)
    (hp : xs.Pairwise (fun u v => c u=c v → c u<d u v)) (nd : (gs.map Prod.fst).Nodup)
    (bounds : ∀g∈gs++ss,occ c xs g.1≤g.2) (labels : ∀v∈xs,c v ∈ (gs++ss).map Prod.fst) :
    bitSearch d (budget ss) gs xs := by
  have le := length_le_total labels
  have cap := total_le_budget ss (fun u hu => bounds u (by simp [hu]))
  have eq : total c xs (gs++ss)=total c xs gs+total c xs ss := by simp [total,sum_join]
  exact bitSearch_complete _ _ _ c hp nd (fun u hu => bounds u (by simp [hu])) (by omega)

end FourRow.Paper
