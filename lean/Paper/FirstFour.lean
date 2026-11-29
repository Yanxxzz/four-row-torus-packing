import Paper.Finite

namespace FourRow.Paper

private theorem excluded3 : directReject 3 7 [4,2,1,1,1,1,1] := by native_decide

theorem exact_3 : ExactNumber 3 8 :=
  exact_of_rejection (finite_table_upper (q := 3) (by decide) (by decide))
    (direct_lower (by decide) _ excluded3)

private theorem excluded4 : directReject 4 6 [8,2,2,1,1,1] := by native_decide

theorem exact_4 : ExactNumber 4 7 :=
  exact_of_rejection (finite_table_upper (q := 4) (by decide) (by decide))
    (direct_lower (by decide) _ excluded4)

private theorem excluded5 : directReject 5 9 [8,3,2,1,1,1,1,1,1] := by native_decide

theorem exact_5 : ExactNumber 5 10 :=
  exact_of_rejection (finite_table_upper (q := 5) (by decide) (by decide))
    (direct_lower (by decide) _ excluded5)

private theorem excluded7 : directReject 7 11 [12,4,2,2,1,1,1,1,1,1,1] := by native_decide

theorem exact_7 : ExactNumber 7 12 :=
  exact_of_rejection (finite_table_upper (q := 7) (by decide) (by decide))
    (direct_lower (by decide) _ excluded7)

end FourRow.Paper
