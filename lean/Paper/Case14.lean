import Paper.MaximalFinite

namespace FourRow.Paper

private theorem checked_14 : canonicalReject 14 12
    [(8,2),(7,2),(6,2),(5,3),(4,4),(3,6),(2,9)] [(9,1),(10,1),(11,1),(12,1)] := by native_decide

theorem exact_14 : ExactNumber 14 13 :=
  exact_of_rejection (finite_table_upper (q := 14) (by decide) (by decide))
    (canonical_lower (by decide) (by decide) (by decide) _ _ checked_14)

end FourRow.Paper
