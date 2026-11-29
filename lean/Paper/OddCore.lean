import Paper.Parity
import Paper.Width11

namespace FourRow.Paper

theorem no_odd_ten_with (cert : RejectsPatterns) {q : Nat} (hq : 11≤q) (ho : q%2=1) : ¬Admits q 10 := by
  intro h
  have e := even_of_ten cert hq h
  omega

theorem odd_exact_with (cert : RejectsPatterns) {q : Nat} (hq : 25≤q) (ho : q%2=1) : ExactNumber q 11 := by
  apply exact_of_rejection _ (no_odd_ten_with cert (by omega) ho)
  have u := all_upper (by omega : 3≤q)
  have eq : paperValue q=11 := by
    by_cases small : q≤30
    · have cases : q=25 ∨ q=27 ∨ q=29 := by omega
      rcases cases with e|e|e <;> subst q <;> decide
    · simp [paperValue,small,tailValue,ho]
  rwa [eq] at u

theorem eventual_exact_with (cert : RejectsPatterns) {q : Nat} (hq : 31≤q) : ExactNumber q (tailValue q) := by
  by_cases odd : q%2=1
  · simpa [tailValue,odd] using odd_exact_with cert (q := q) (by omega) odd
  · have he := even_exact hq (show q%2=0 by omega)
    by_cases dvd : 16∣q
    · simpa [tailValue,odd,dvd,Nat.mod_eq_zero_of_dvd dvd] using he
    · have n : q%16≠0 := fun h => dvd (Nat.dvd_of_mod_eq_zero h)
      simpa [tailValue,odd,dvd,n] using he

theorem exactNumber_unique {q a b : Nat} (ha : ExactNumber q a) (hb : ExactNumber q b) : a=b :=
  Nat.le_antisymm (ha.2 _ hb.1) (hb.2 _ ha.1)

/-- Fourteen is the least bound valid for all q≥3, attained exactly at q=11. -/
theorem fourteen_maximum :
    (∀ q, 3≤q → Admits q 14) ∧ (∀ k, (∀ q, 3≤q → Admits q k) → 14≤k) ∧
      (∀ q, 3≤q → (ExactNumber q 14 ↔ q=11)) := by
  refine ⟨fun _ h => (uniform_upper h).1,fun k h => exact_11.2 k (h 11 (by decide)),?_⟩
  intro q h
  constructor
  · intro e
    by_cases same : q=11
    · exact same
    · have b := e.2 _ ((uniform_upper h).2 same); omega
  · rintro rfl; exact exact_11

end FourRow.Paper
