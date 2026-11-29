import Paper.Finite

namespace FourRow.Paper

private theorem excluded11 : finiteCheck 11 13
    [(3,4),(5,2),(4,3),(6,2),(2,7)] [(7,1),(8,1),(9,1),(10,1),(11,1),(12,1),(13,1)] = true := by native_decide

theorem exact_11 : ExactNumber 11 14 :=
  exact_of_rejection (finite_table_upper (q := 11) (by decide) (by decide))
    (finite_lower (by decide) _ _ excluded11)

end FourRow.Paper
