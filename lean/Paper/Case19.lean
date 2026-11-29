import Paper.MaximalFinite

namespace FourRow.Paper

private theorem checked_19 : canonicalReject 19 12
    [(10,2),(9,2),(8,2),(7,2),(6,3),(5,4),(4,6),(3,8),(2,12)] [(11,1),(12,1)] := by native_decide

theorem exact_19 : ExactNumber 19 13 :=
  exact_of_rejection (finite_table_upper (q := 19) (by decide) (by decide))
    (canonical_lower (by decide) (by decide) (by decide) _ _ checked_19)

end FourRow.Paper
