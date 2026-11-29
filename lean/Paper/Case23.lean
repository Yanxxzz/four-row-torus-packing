import Paper.MaximalFinite

namespace FourRow.Paper

private theorem checked_23 : canonicalReject 23 11
    [(11,2),(10,2),(9,2),(8,3),(7,3),(6,4),(5,5),(4,7),(3,10),(2,15)] [] := by native_decide

theorem exact_23 : ExactNumber 23 12 :=
  exact_of_rejection (finite_table_upper (q := 23) (by decide) (by decide))
    (canonical_lower (by decide) (by decide) (by decide) _ _ checked_23)

end FourRow.Paper
