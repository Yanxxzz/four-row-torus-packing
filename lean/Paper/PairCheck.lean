import Paper.PairGraph

namespace FourRow.Paper.PairGraph

private theorem cyclesChecked : shortens = true ∧ cutsFail = true := by native_decide

theorem excludes_single {t : Nat} {first last : Word} (sf : first∈states) (path : last∈ends t first)
    (cut : bridge last first) (lo : 3≤t) (odd : t%2=1) : t%8=3 := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases long : 15≤t
    · have e : t=15+(t-15) := by omega
      rw [e,ends_add] at path
      obtain ⟨middle,pre,post⟩ := List.mem_flatMap.mp path
      have h := List.all_eq_true.mp (List.all_eq_true.mp cyclesChecked.1 first sf) middle pre
      have seven := List.contains_iff_mem.mp h
      have shorter := append_path seven post
      have res := ih (7+(t-15)) (by omega) shorter (by omega) (by omega)
      omega
    · by_cases hit : t%8=3
      · exact hit
      · have bad : t∈[5,7,9,13] := by simp; omega
        have a := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp cyclesChecked.2 first sf) t bad) last path
        simp [cut] at a

end FourRow.Paper.PairGraph
