import Paper.PairCheck

namespace FourRow.Paper.PairGraph

/-- For the numerical table the exceptional label is normalized to the first slot. -/
def topBridge (last first : Word) := (List.range' 4 6).any fun c => bridgeWalk last ((10,c)::first.reverse)
def closedAt (t : Nat) := states.any fun w => (ends t w).any fun v => topBridge v w

theorem ordinary_table :
    ([1,2,3,4].map (fun t => (ends t []).length))=[30,360,1224,1440] ∧ states.Nodup ∧
    (states.map (fun w => (successors w).length)).sum=1192 := by native_decide

theorem marked_table :
    (states.map (fun last => states.countP (topBridge last))).sum=52720 ∧
    (List.range 15).filter closedAt=[3,8,11,12] := by native_decide

private theorem equal_sets : states.all (fun w => let a := ends 7 w; let b := ends 15 w
    (a.all b.contains) && b.all a.contains) := by native_decide

theorem seven_equals_fifteen {u : Word} (valid : u∈states) (v : Word) : v∈ends 7 u ↔ v∈ends 15 u := by
  have e := List.all_eq_true.mp equal_sets u valid
  simp only [Bool.and_eq_true] at e
  exact ⟨fun h => List.contains_iff_mem.mp (List.all_eq_true.mp e.1 v h),
    fun h => List.contains_iff_mem.mp (List.all_eq_true.mp e.2 v h)⟩

end FourRow.Paper.PairGraph
