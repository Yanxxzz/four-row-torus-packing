import Paper.MaximalFinite

namespace FourRow.Paper

private theorem checked_17 : canonicalReject 17 11
    [(9,2),(8,2),(7,2),(6,3),(5,4),(4,5),(3,8),(2,11)] [(10,1),(11,1)] := by native_decide

theorem exact_17 : ExactNumber 17 12 :=
  exact_of_rejection (finite_table_upper (q := 17) (by decide) (by decide))
    (canonical_lower (by decide) (by decide) (by decide) _ _ checked_17)

end FourRow.Paper
