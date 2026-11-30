import Recheck
import Paper.Odd
import Paper.SpectrumCore
import Paper.Rigidity
import Paper.OneUse
import Paper.LowDistances
import Paper.PairTable
import Paper.CylinderChecker
import Paper.SmallValues
import Paper.StripMotif

namespace FourRow.Paper

/-- All 28 finite cases and the infinite tail, from the graph-walk definition. -/
theorem full_classification {q : Nat} (hq : 3≤q) : ExactNumber q (paperValue q) :=
  full_classification_with certified_obstructions hq

theorem period_and_onset :
    (∀q,31≤q → ∀k,ExactNumber q k ↔ ExactNumber (q+16) k) ∧
    (∀p N, 0<p → (∀q,N≤q → ∀k,ExactNumber q k ↔ ExactNumber (q+p) k) → 16∣p ∧ 31≤N) :=
  period_and_onset_with certified_obstructions

theorem restricted_maxima :
    (∀q,20≤q → Admits q 12) ∧ ExactNumber 23 12 ∧
    (∀q,24≤q → Admits q 11) ∧ ExactNumber 25 11 :=
  restricted_maxima_with certified_obstructions

theorem checkerboard_after_maximizing {q} (hq : 11≤q) {c : Vertex q→Nat}
    (h : GraphPackingK 10 (torusEdge q) c) (dom : ∀v,Dominated c v) :
    ∃a, doubled a ∧ ∀j,stream (by omega) c j=checker a j :=
  checker_stream certified_obstructions hq h dom

/-- Allow every label from 1 through 9, with no surjectivity requirement. -/
theorem admits_nine_all_widths {q : Nat} (hq : 3 ≤ q) :
    Admits q 9 ↔ q = 3 ∨ q = 4 ∨ q = 8 ∨ 16 ∣ q := by
  by_cases large : 10 ≤ q
  · rw [nine_iff_sixteen_dvd large]
    omega
  · have small : ∀ j : Fin 10, 3 ≤ j.val →
        (paperValue j.val ≤ 9 ↔ j.val = 3 ∨ j.val = 4 ∨ j.val = 8 ∨ 16 ∣ j.val) := by
      decide
    have least := full_classification hq
    rw [← small ⟨q, by omega⟩ hq]
    constructor
    · exact least.2 9
    · intro le
      obtain ⟨c, hc⟩ := least.1
      exact ⟨c, hc.mono le⟩

/-- Nine is the earliest starting width for the equivalence with divisibility by 16. -/
theorem sharp_nine_cutoff (N : Nat) :
    (∀ q : Nat, 3 ≤ q → N ≤ q → (Admits q 9 ↔ 16 ∣ q)) ↔ 9 ≤ N := by
  constructor
  · intro h
    by_cases enough : 9 ≤ N
    · exact enough
    · have impossible : 16 ∣ 8 := (h 8 (by decide) (by omega)).mp exact_8.1
      omega
  · intro enough q hq hN
    rw [admits_nine_all_widths hq]
    omega

/-- Number of labeled maps into the palette 1,...,9 for every simple four-row torus. -/
def nineTotal (q : Nat) : Nat :=
  if q=3 then 2721600 else if q=4 then 2911680 else if q=8 then 2304
  else if 16∣q then 8*(64+16*4^(q/16)) else 0

theorem labeled_nine_all_widths {q : Nat} (hq : 3≤q) : HasCard (NineColors q) (nineTotal q) := by
  by_cases three : q=3
  · subst q; exact small_nine_counts.1
  by_cases four : q=4
  · subst q; exact small_nine_counts.2.1
  by_cases eight : q=8
  · subst q; exact small_nine_counts.2.2
  simp only [nineTotal,if_neg three,if_neg four,if_neg eight]
  split
  next multiple =>
    obtain ⟨s,rfl⟩ := multiple
    simpa using labeled_nine_count (s := s) (by omega)
  next nonmultiple =>
    have empty : ¬Admits q 9 := by rw [admits_nine_all_widths hq]; simp [three,four,eight,nonmultiple]
    exact ⟨Fin.elim0,fun i _ _ => Fin.elim0 i,fun c => (empty ⟨c.val,c.property⟩).elim⟩

end FourRow.Paper
