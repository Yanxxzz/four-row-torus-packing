import Paper.MaximalFinite

namespace FourRow.Paper

private theorem checked_15 : canonicalReject 15 12
    [(8,2),(7,2),(6,2),(5,3),(4,4),(3,6),(2,10)] [(9,1),(10,1),(11,1),(12,1)] := by native_decide

theorem exact_15 : ExactNumber 15 13 :=
  exact_of_rejection (finite_table_upper (q := 15) (by decide) (by decide))
    (canonical_lower (by decide) (by decide) (by decide) _ _ checked_15)

end FourRow.Paper
