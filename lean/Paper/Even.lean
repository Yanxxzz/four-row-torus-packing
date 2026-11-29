import Paper.Upper

namespace FourRow.Paper

/-- The complete even part of the eventual table. -/
theorem even_exact {q : Nat} (hq : 31 ≤ q) (he : q%2=0) :
    ExactNumber q (if 16 ∣ q then 9 else 10) := by
  by_cases h : 16 ∣ q
  · rw [if_pos h]; exact (exact_nine_iff_sixteen_dvd (by omega)).2 h
  · rw [if_neg h]
    have hh := eventual_upper hq
    rw [show tailValue q=10 by simp [tailValue,he,Nat.mod_eq_zero_of_dvd,h,
      show q%16 ≠ 0 from fun e => h (Nat.dvd_of_mod_eq_zero e)]] at hh
    exact ⟨hh,fun _ => ten_lower_of_not_sixteen (by omega) h⟩

/-- Fourteen colors suffice at every width. At any width other than eleven
    the supplied construction already uses at most thirteen. -/
theorem uniform_upper {q : Nat} (hq : 3 ≤ q) :
    Admits q 14 ∧ (q ≠ 11 → Admits q 13) := by
  have H : ∀ i : Fin 28, tableBound (i.val+3) ≤ 14 ∧
      (i.val+3 ≠ 11 → tableBound (i.val+3) ≤ 13) := by decide
  have hi : paperValue q ≤ 14 ∧ (q ≠ 11 → paperValue q ≤ 13) := by
    unfold paperValue
    split
    · simpa [show q-3+3=q by omega] using H ⟨q-3,by omega⟩
    · unfold tailValue; by_cases a : q%2=1 <;> by_cases b : q%16=0 <;> simp [a,b]
  exact ⟨admits_mono (all_upper hq) hi.1,fun h => admits_mono (all_upper hq) (hi.2 h)⟩

/-- Any eventual period of the exact chromatic numbers is divisible by sixteen. -/
theorem eventual_period_multiple {p N : Nat}
    (h : ∀ q, N ≤ q → ∀ k, ExactNumber q k ↔ ExactNumber (q+p) k) : 16 ∣ p := by
  let q := 16*(N+1)
  have e : ExactNumber q 9 := (exact_nine_iff_sixteen_dvd (q := q) (by dsimp [q]; omega)).2
    ⟨N+1,rfl⟩
  have eqp := (h q (by dsimp [q]; omega) 9).mp e
  have dv := (exact_nine_iff_sixteen_dvd (q := q+p) (by dsimp [q]; omega)).mp eqp
  obtain ⟨t,ht⟩ := dv
  exact Nat.dvd_of_mod_eq_zero (by dsimp [q] at ht; omega)

end FourRow.Paper
