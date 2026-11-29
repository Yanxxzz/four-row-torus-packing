import FourRow.Search

namespace FourRow

/-- Exhausting the search rejects every branch with an eight-column middle free of nines. -/
theorem windowSearch_empty : Search.windowTest = false := by native_decide

/-- In any packing nine-coloring exactly one vertex of columns 6 through 13 is a nine. -/
theorem twentyColumnWindow (c : Vertex 20 → Nat) (hc : Packing stripDist c) :
    ∃ u, (Middle u ∧ c u = 9) ∧ ∀ v, Middle v → c v = 9 → v = u := by
  have hex : ∃ u, Middle u ∧ c u = 9 := by
    apply Classical.byContradiction
    intro hn
    exact Search.no_missing_of_test windowSearch_empty c hc
      (fun v hm h9 => hn ⟨v,hm,h9⟩)
  obtain ⟨u,hu,hn⟩ := hex
  refine ⟨u, ⟨hu, hn⟩, ?_⟩
  intro v hv h9
  apply Classical.byContradiction
  intro hne
  have hd := hc.2 v u hne (h9.trans hn.symm)
  have hs := middle_dist_le v u hv hu
  omega

end FourRow
