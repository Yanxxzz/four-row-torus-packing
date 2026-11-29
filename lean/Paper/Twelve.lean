import Paper.Finite

namespace FourRow.Paper

private theorem excluded12 : finiteCheck 12 10
    [(7,2),(6,2),(5,2),(4,4),(3,6),(2,8)] [(8,1),(9,1),(10,1)] = true := by native_decide

theorem exact_12 : ExactNumber 12 11 :=
  exact_of_rejection (finite_table_upper (q := 12) (by decide) (by decide))
    (finite_lower (by decide) _ _ excluded12)

end FourRow.Paper
