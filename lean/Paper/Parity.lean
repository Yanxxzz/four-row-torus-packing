import Paper.Phase

namespace FourRow.Paper

theorem all_double_phases {m : Nat→Nat} (legal : LegalStream m)
    (dense : ∀ j, ∃ i, i<6 ∧ doubled (m (j+i))) (d x : Nat) (hx : 4≤x)
    (left : doubled (m x)) (right : doubled (m (x+d))) :
    phase x (m x) = phase (x+d) (m (x+d)) := by
  induction d using Nat.strongRecOn generalizing x with
  | ind d ih =>
    by_cases zero : d=0
    · simp [zero]
    by_cases inside : ∃ t, 0<t ∧ t<d ∧ doubled (m (x+t))
    · obtain ⟨t,ht,hd,hm⟩ := inside
      have a := ih t hd x hx left hm
      have endpt : x+t+(d-t)=x+d := by omega
      have b := ih (d-t) (by omega) (x+t) (by omega) hm (endpt.symm ▸ right)
      rw [endpt] at b; exact a.trans b
    · have near : d≤6 := by
        obtain ⟨t,ht,hm⟩ := dense (x+1)
        by_cases hn : d≤6
        · exact hn
        · exact False.elim (inside ⟨t+1,by omega,by omega,by rwa [show x+(t+1)=x+1+t by omega]⟩)
      apply adjacent_phase legal x d hx (by omega) near left right
      exact fun t a b hm => inside ⟨t,a,b,hm⟩

/-- Once the finite obstructions have been certified, every ten-coloring has
    even period. The proof also applies when a local window wraps around. -/
theorem even_of_ten (cert : RejectsPatterns) {q : Nat} (hq : 11≤q)
    (a : Admits q 10) : q%2=0 := by
  obtain ⟨c,hc⟩ := a
  obtain ⟨b,hb,_,hd⟩ := maximal_first hc (by decide)
  let m := stream (by omega : 0<q) b
  have H (j : Nat) := linear_masks (window_sites (by omega : 10<q) hb j 2)
  have legal : LegalStream m := {
    masksAt := fun j => by simpa [m,shift_mask] using (H j).1 0 (by decide)
    adjacent := fun j => by simpa [m,shift_mask] using (H j).2 0 (by decide)
    dominates := stream_dominated (by omega) hd
    unblocked := legal_unblocked cert hq hb }
  have dense (j : Nat) : ∃ i, i<6 ∧ doubled (m (j+i)) := by
    obtain ⟨v,hv,dv⟩ := six_column_double_on_torus hq hb j
    rw [word_stream,Nat.add_zero] at hv
    obtain ⟨i,hi,e⟩ := mem_sample.mp hv
    exact ⟨i,hi,by change doubled (stream _ b (j+i)); rwa [e]⟩
  obtain ⟨i,_,double⟩ := dense 4
  have per : m (4+i+q)=m (4+i) := stream_period .. 
  have same := all_double_phases legal dense q (4+i) (by omega) double (per.symm ▸ double)
  rw [per] at same
  unfold phase at same
  split at same <;> omega

end FourRow.Paper
