import Paper.OddCore
import Paper.CheckerBounds
import Paper.FirstFour
import Paper.FirstCover
import Paper.Twelve
import Paper.Thirteen
import Paper.Case14
import Paper.Case15
import Paper.Case17
import Paper.Case18
import Paper.Case19
import Paper.Case23

namespace FourRow.Paper

theorem full_classification_with (cert : RejectsPatterns) {q : Nat} (hq : 3≤q) : ExactNumber q (paperValue q) := by
  by_cases small : q≤30
  · have members : ∀ i : Fin 28, 3 + i.val ∈
        ([3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
          17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] : List Nat) := by decide
    have cases := members ⟨q - 3, by omega⟩
    change 3 + (q - 3) ∈ _ at cases
    rw [show 3 + (q - 3) = q by omega] at cases
    simp only [List.mem_cons, List.not_mem_nil, or_false] at cases
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact exact_3
    · exact exact_4
    · exact exact_5
    · exact exact_6
    · exact exact_7
    · exact exact_8
    · exact exact_9
    · exact exact_10
    · exact exact_11
    · exact exact_12
    · exact exact_13
    · exact exact_14
    · exact exact_15
    · exact (exact_nine_iff_sixteen_dvd (by decide)).2 (by decide)
    · exact exact_17
    · exact exact_18
    · exact exact_19
    · exact four_exact_ten.1
    · exact exact_of_rejection (finite_table_upper (q := 21) (by decide) (by decide)) (no_odd_ten_with cert (by decide) (by decide))
    · exact (exceptions_from_checks cert).1
    · exact exact_23
    · exact four_exact_ten.2.1
    · exact odd_exact_with cert (by decide) (by decide)
    · exact four_exact_ten.2.2.1
    · exact odd_exact_with cert (by decide) (by decide)
    · exact four_exact_ten.2.2.2
    · exact odd_exact_with cert (by decide) (by decide)
    · exact (exceptions_from_checks cert).2
  · exact (show paperValue q=tailValue q by simp [paperValue,small]).symm ▸ eventual_exact_with cert (by omega)

theorem tail_period (q : Nat) : tailValue (q+16)=tailValue q := by
  simp [tailValue,show (q+16)%2=q%2 by omega]

theorem period_and_onset_with (cert : RejectsPatterns) :
    (∀q,31≤q → ∀k,ExactNumber q k ↔ ExactNumber (q+16) k) ∧
    (∀p N, 0<p → (∀q,N≤q → ∀k,ExactNumber q k ↔ ExactNumber (q+p) k) → 16∣p ∧ 31≤N) := by
  constructor
  · intro q hq k
    have a := eventual_exact_with cert hq
    have b := eventual_exact_with cert (q := q+16) (by omega)
    rw [tail_period] at b
    exact ⟨fun e => (exactNumber_unique a e) ▸ b,fun e => (exactNumber_unique b e) ▸ a⟩
  · intro p N pos hyp
    have dv := eventual_period_multiple hyp
    refine ⟨dv,?_⟩
    by_cases later : 31≤N
    · exact later
    · have ex := (hyp 30 (by omega) 11).mp (exceptions_from_checks cert).2
      obtain ⟨t,et⟩ := dv
      have b := eventual_exact_with cert (q := 30+p) (by omega)
      have h : tailValue (30+p)=10 := by simp [tailValue,show (30+p)%2=0 by omega,show (30+p)%16=14 by omega]
      rw [h] at b; have := exactNumber_unique ex b; omega

theorem restricted_maxima_with (cert : RejectsPatterns) :
    (∀q,20≤q → Admits q 12) ∧ ExactNumber 23 12 ∧
    (∀q,24≤q → Admits q 11) ∧ ExactNumber 25 11 := by
  have b (q : Nat) (hq : 20≤q) : paperValue q≤12 ∧ (24≤q → paperValue q≤11) := by
    by_cases small : q≤30
    · have check : ∀i : Fin 11, paperValue (20+i.val)≤12 ∧ (24≤20+i.val → paperValue (20+i.val)≤11) := by decide
      simpa [show 20+(q-20)=q by omega] using check ⟨q-20,by omega⟩
    · simp only [paperValue,if_neg small,tailValue]; by_cases a : q%2=1 <;> by_cases b : q%16=0 <;> simp [a,b]
  exact ⟨fun q h => admits_mono (all_upper (by omega)) (b q h).1,exact_23,
    fun q h => admits_mono (all_upper (by omega)) ((b q (by omega)).2 h),odd_exact_with cert (by decide) (by decide)⟩

end FourRow.Paper
