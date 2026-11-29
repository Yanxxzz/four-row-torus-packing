import Paper.Cover

namespace FourRow.Paper

def capsOK (d : Distance) (xs : List Nat) (gs : List Limit) :=
  gs.all fun g => atMost d g.1 g.2 xs

theorem sum_join (a b : List Nat) : (a++b).sum = a.sum+b.sum := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_assoc]

theorem capsOK_sound {d : Distance} {xs : List Nat} {c : Nat → Nat}
    (h : xs.Pairwise (fun u v => c u=c v → c u<d u v)) {gs : List Limit}
    (hc : capsOK d xs gs) : ∀ g ∈ gs, occ c xs g.1 ≤ g.2 :=
  fun g hg => atMost_sound h (List.all_eq_true.mp hc g hg)

theorem total_le_budget {c : Nat → Nat} {xs : List Nat} (gs : List Limit)
    (h : ∀ g ∈ gs, occ c xs g.1 ≤ g.2) : total c xs gs ≤ budget gs := by
  induction gs with
  | nil => simp [total,budget]
  | cons g gs ih => exact Nat.add_le_add (h _ (by simp)) (ih fun v hv => h v (by simp [hv]))

theorem total_cons (c : Nat → Nat) (xs : List Nat) (v : Nat) (gs : List Limit) :
    total c (v::xs) gs = total c xs gs + (gs.map Prod.fst).count (c v) := by
  induction gs with
  | nil => simp [total]
  | cons g gs ih =>
    change occ c (v::xs) g.1 + total c (v::xs) gs = _
    rw [ih]
    change _ = (occ c xs g.1 + total c xs gs) + (g.1 :: _).count (c v)
    unfold occ; rw [List.countP_cons,List.count_cons]
    by_cases e : c v=g.1 <;> simp [e,Ne.symm] <;> omega

theorem length_le_total {c : Nat → Nat} {xs : List Nat} {gs : List Limit}
    (h : ∀ v ∈ xs, c v ∈ gs.map Prod.fst) : xs.length ≤ total c xs gs := by
  induction xs with
  | nil => simp
  | cons v vs ih =>
    have hh := ih fun u hu => h u (by simp [hu])
    have mem := h v (by simp)
    have inc := List.count_pos_iff.mpr mem
    rw [total_cons,List.length_cons]; omega

theorem budget_after_filter {c : Nat → Nat} {xs : List Nat} {gs : List Limit}
    (h : ∀ g ∈ gs, occ c xs g.1 ≤ g.2) (p : Nat → Bool) :
    ∀ g ∈ gs, occ c (xs.filter p) g.1 ≤ g.2 := fun g hg =>
  Nat.le_trans List.filter_sublist.countP_le (h g hg)

/-- For a proposed classification of the remaining labels into packing classes and
    singleton labels, a legal coloring forces the residual search to accept. -/
theorem residual_accepts {d : Distance} {c : Nat → Nat} {xs : List Nat} (gs ss : List Limit)
    (hp : xs.Pairwise (fun u v => c u=c v → c u<d u v))
    (hd : (gs.map Prod.fst).Nodup) (hb : ∀ g ∈ gs++ss, occ c xs g.1 ≤ g.2)
    (hl : ∀ v ∈ xs, c v ∈ (gs++ss).map Prod.fst) :
    xs.length ≤ budget (gs++ss) ∧ coverSearch d (budget ss) gs xs := by
  have le := length_le_total hl
  have ls := total_le_budget ss (fun u hu => hb u (by simp [hu]))
  have t : total c xs (gs++ss) = total c xs gs + total c xs ss := by simp [total,sum_join]
  constructor
  · exact Nat.le_trans le (total_le_budget _ hb)
  · apply coverSearch_complete _ _ _ c hp hd (fun u hu => hb u (by simp [hu])); omega

def directReject (q k : Nat) (caps : List Nat) := Id.run do
  let gs := (List.range caps.length).zipWith (fun j b => (j+1,b)) caps
  return decide (gs.map Prod.fst = (List.range k).map (·+1)) &&
    capsOK (flatDist q) (List.range (4*q)) gs && decide (budget gs < 4*q)

theorem direct_lower {q k : Nat} (hq : 0<q) (caps : List Nat) (h : directReject q k caps) :
    ¬ Admits q k := by
  intro a
  obtain ⟨c,hc⟩ := torus_sites hq a
  let gs := (List.range caps.length).zipWith (fun j b => (j+1,b)) caps
  change ((_ && capsOK _ _ gs) && decide (budget gs < 4*q)) = true at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨ids,tests⟩,sum⟩ := h
  have ids' : gs.map Prod.fst = (List.range k).map (·+1) := of_decide_eq_true ids
  have hh := total_le_budget gs (capsOK_sound hc.pairs tests)
  have le : (List.range (4*q)).length ≤ total c (List.range (4*q)) gs := by
    apply length_le_total
    intro v hv
    obtain ⟨l,b⟩ := hc.palette v hv
    rw [ids']; apply List.mem_map.mpr
    exact ⟨c v-1,List.mem_range.mpr (by omega),by omega⟩
  rw [List.length_range] at le
  have := of_decide_eq_true sum; omega

end FourRow.Paper
