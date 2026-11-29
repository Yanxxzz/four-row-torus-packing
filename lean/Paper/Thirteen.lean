import Paper.Finite

namespace FourRow.Paper

private theorem excluded13 : finiteCheck 13 12
    [(7,2),(6,2),(5,2),(4,4),(3,6),(2,8)] [(8,1),(9,1),(10,1),(11,1),(12,1)] = true := by native_decide

theorem exact_13 : ExactNumber 13 13 :=
  exact_of_rejection (finite_table_upper (q := 13) (by decide) (by decide))
    (finite_lower (by decide) _ _ excluded13)

end FourRow.Paper
