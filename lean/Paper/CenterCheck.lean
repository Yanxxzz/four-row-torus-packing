import Paper.Anchor

namespace FourRow.Paper.Anchor

/-- Every legal 48-column window with the prescribed alternating nines
    has one of the 32 listed sixteen-column middle blocks. -/
private theorem all_centers : test := by native_decide

theorem center_catalog {c : Nat→Nat} (pack : OnSites linearDist c (List.range 192) 1 9)
    (pattern : ∀v,v<192 → (c v=9 ↔ mark9 v)) :
    (List.range 64).map (fun i => c (64+i)) ∈ blocks9.toList :=
  codes_of_test all_centers pack pattern

end FourRow.Paper.Anchor
