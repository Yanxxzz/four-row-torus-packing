import Recheck
import Paper.Odd
import Paper.SpectrumCore
import Paper.Rigidity
import Paper.OneUse
import Paper.LowDistances
import Paper.PairTable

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

end FourRow.Paper
