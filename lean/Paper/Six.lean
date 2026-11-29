import Paper.Lift

namespace FourRow.Paper

def doubled (m : Nat) := m=5 ∨ m=10

private theorem nonDouble_size : ∀ m : Fin 16, m.val ∈ masks → ¬doubled m.val →
    3 ≤ (holeRows m.val).length := by unfold doubled; decide

private theorem sparse_cost {w : List Nat} {prev : Nat} (h : goodWord prev w)
    (hs : ∀ m ∈ w, ¬doubled m) : 3*w.length ≤ cost w := by
  induction w generalizing prev with
  | nil => decide
  | cons m ms ih =>
    obtain ⟨hm,_,ht⟩ := h
    have top : m<16 := by simp [masks] at hm; omega
    have h3 := nonDouble_size ⟨m,top⟩ hm (hs m (by simp))
    change 3 ≤ (holeRows m).length at h3
    have rest := ih ht fun a ha => hs a (by simp [ha])
    change 3*(ms.length+1) ≤ (holeRows m).length+cost ms; omega

theorem linear_masks {n k : Nat} {c : Nat → Nat} (h : OnSites linearDist c (List.range (4*n)) 1 k) :
    (∀ j, j<n → (maskAt c j).val ∈ masks) ∧
    (∀ j, j+1<n → allowed (maskAt c j).val (maskAt c (j+1)).val) := by
  constructor
  · intro j hj
    apply shape_masks
    intro r s hrs hr hs
    rw [mask_bit _ _ _ r.isLt] at hr
    rw [mask_bit _ _ _ s.isLt] at hs
    have er := beq_iff_eq.mp hr
    have es := beq_iff_eq.mp hs
    have rs := r.isLt; have ss := s.isLt
    have b := ordered_sites h (u := 4*j+r.val) (v := 4*j+s.val) (by omega) (by omega) (er.trans es.symm)
    rw [er] at b
    simpa [linearDist,rowDist,show (4*j+r.val)/4=j by omega,show (4*j+s.val)/4=j by omega,
      show (4*j+r.val)%4=r.val by omega,show (4*j+s.val)%4=s.val by omega,gap] using b
  · intro j hj r ⟨left,right⟩
    rw [mask_bit _ _ _ r.isLt] at left right
    have el := beq_iff_eq.mp left; have er := beq_iff_eq.mp right
    have hr := r.isLt
    have b := ordered_sites h (u := 4*j+r.val) (v := 4*(j+1)+r.val) (by omega) (by omega)
      (el.trans er.symm)
    rw [el] at b; unfold linearDist cyclicGap gap at b; omega

private def sixCaps : List Limit := [(2,4),(3,3),(4,2),(5,2),(6,2),(7,1),(8,1),(9,1),(10,1)]
private theorem sixChecked : capsOK linearDist (List.range 24) sixCaps := by decide
private theorem sixLabels : ∀ i : Fin 11, 2 ≤ i.val → i.val ∈ sixCaps.map Prod.fst := by decide

/-- Any six consecutive columns in a packing ten-coloring contain a double
    first-color column. Without a double there would be at least 18 holes,
    whereas the nine other colors can cover only 17. -/
theorem six_column_double {c : Nat → Nat} (h : OnSites linearDist c (List.range 24) 1 10) :
    ∃ m ∈ word c 0 6, doubled m := by
  apply Classical.byContradiction; intro none
  have hs (m) (hm : m ∈ word c 0 6) : ¬doubled m := fun hd => none ⟨m,hm,hd⟩
  have h' : OnSites linearDist c (List.range (4*6)) 1 10 := h
  obtain ⟨hm,ha⟩ := linear_masks h'
  have hg := word_good hm ha 0 6 0 (by decide) (fun _ r => by simp)
  have many := sparse_cost hg hs
  let p := fun v => !(c v == 1)
  have H : holes 0 (word c 0 6) = (List.range 24).filter p := by
    simpa [p,List.range_eq_range'] using holes_word c 0 6
  rw [← holes_length 0, H, word_length] at many
  have ub := total_le_budget sixCaps (budget_after_filter (capsOK_sound h.pairs sixChecked) p)
  have lb : ((List.range 24).filter p).length ≤ total c ((List.range 24).filter p) sixCaps := by
    apply length_le_total; intro v hv
    obtain ⟨mem,col⟩ := List.mem_filter.mp hv
    obtain ⟨lo,hi⟩ := h.palette v mem
    have ne : c v ≠ 1 := by simpa [p] using col
    exact sixLabels ⟨c v,by omega⟩ (by simpa using (show 2≤c v by omega))
  have val : budget sixCaps=17 := by decide
  omega

theorem six_column_double_on_torus {q : Nat} (hq : 11≤q) {c : Vertex q→Nat}
    (hc : GraphPackingK 10 (torusEdge q) c) (j : Nat) :
    ∃ m ∈ word (flatWindow (by omega) c j) 0 6, doubled m :=
  six_column_double (window_sites (by omega) hc j 6)

end FourRow.Paper
