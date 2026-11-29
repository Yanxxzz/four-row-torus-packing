import Paper.Finite

namespace FourRow.Paper

private theorem excluded6 : finiteCheck 6 10
    [(4,2),(3,2),(2,4)] [(5,1),(6,1),(7,1),(8,1),(9,1),(10,1)] = true := by native_decide

theorem exact_6 : ExactNumber 6 11 :=
  exact_of_rejection (finite_table_upper (q := 6) (by decide) (by decide))
    (finite_lower (by decide) _ _ excluded6)

private theorem excluded8 : finiteCheck 8 8
    [(5,2),(4,2),(3,4),(2,5)] [(6,1),(7,1),(8,1)] = true := by native_decide

theorem exact_8 : ExactNumber 8 9 :=
  exact_of_rejection (finite_table_upper (q := 8) (by decide) (by decide))
    (finite_lower (by decide) _ _ excluded8)

private theorem excluded9 : finiteCheck 9 11
    [(5,2),(4,2),(3,4),(2,6)] [(6,1),(7,1),(8,1),(9,1),(10,1),(11,1)] = true := by native_decide

theorem exact_9 : ExactNumber 9 12 :=
  exact_of_rejection (finite_table_upper (q := 9) (by decide) (by decide))
    (finite_lower (by decide) _ _ excluded9)

private theorem excluded10 : finiteCheck 10 12
    [(6,2),(5,2),(4,2),(3,4),(2,6)] [(7,1),(8,1),(9,1),(10,1),(11,1),(12,1)] = true := by native_decide

theorem exact_10 : ExactNumber 10 13 :=
  exact_of_rejection (finite_table_upper (q := 10) (by decide) (by decide))
    (finite_lower (by decide) _ _ excluded10)

end FourRow.Paper
