import Paper.SingletonCount

namespace FourRow.Paper

open SmallCount in
private theorem count_three : SmallCount.total 3=2721600 := by
  have diameter : ∀ u v : Fin 12, flatDist 3 u.val v.val ≤ 3 := by decide
  calc
    SmallCount.total 3 = singletonTotal 3 [1,2] [3,4,5,6,7,8,9] := singleton_total _ _ rfl
      (by intro i hi j hj; simp at hi hj; omega) (by decide)
      (by intro u v i hi; have := diameter u v; simp at hi; omega)
    _ = 2721600 := by native_decide

open SmallCount in
private theorem count_four : SmallCount.total 4=2911680 := by
  have diameter : ∀ u v : Fin 16, flatDist 4 u.val v.val ≤ 4 := by decide
  calc
    SmallCount.total 4 = singletonTotal 4 [1,2,3] [4,5,6,7,8,9] := singleton_total _ _ rfl
      (by intro i hi j hj; simp at hi hj; omega) (by decide)
      (by intro u v i hi; have := diameter u v; simp at hi; omega)
    _ = 2911680 := by native_decide

open SmallCount in
private theorem count_eight : SmallCount.total 8=2304 := by
  have diameter : ∀ u v : Fin 32, flatDist 8 u.val v.val ≤ 6 := by native_decide
  calc
    SmallCount.total 8 = singletonTotal 8 [1,2,3,4,5] [6,7,8,9] := singleton_total _ _ rfl
      (by intro i hi j hj; simp at hi hj; omega) (by decide)
      (by intro u v i hi; have := diameter u v; simp at hi; omega)
    _ = 2304 := by native_decide

theorem small_nine_counts :
    HasCard (NineColors 3) 2721600 ∧ HasCard (NineColors 4) 2911680 ∧ HasCard (NineColors 8) 2304 := by
  rw [← count_three,← count_four,← count_eight]
  exact ⟨SmallCount.cardinality (by decide),SmallCount.cardinality (by decide),
    SmallCount.cardinality (by decide)⟩

end FourRow.Paper
