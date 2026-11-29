import FourRow.Window
import FourRow.Sharpness
import FourRow.Period
import FourRow.Graph

namespace FourRow

private theorem windowHasNine : WindowHasNine :=
  fun w hw => let ⟨v,hv,_⟩ := twentyColumnWindow w hw; ⟨v,hv⟩

/-- Every four-row torus admitting a packing nine-coloring, at circumference
    at least ten, has circumference divisible by sixteen. -/
theorem sixteen_dvd_of_packing {q : Nat} (hq : 10 ≤ q)
    (c : Vertex q → Nat) (hc : Packing torusDist c) : 16 ∣ q :=
  period_from_window windowHasNine hq c hc

/-- The graph version of the twenty-column lemma, stated using edges and walks. -/
theorem twentyColumnWindow_graph (c : Vertex 20 → Nat) (hc : GraphPacking (stripEdge 20) c) :
    ∃ u, (Middle u ∧ c u = 9) ∧ ∀ v, Middle v → c v = 9 → v = u :=
  twentyColumnWindow c ((graphPacking_strip_iff c).mp hc)

/-- With six columns on the left and five on the right the conclusion can fail. -/
theorem nineteenColumnWitness_graph :
    ∃ c : Vertex 19 → Nat, GraphPacking (stripEdge 19) c ∧
      ∀ v, 6 ≤ v.1.val → v.1.val < 14 → c v ≠ 9 := by
  obtain ⟨c, hc, hm⟩ := nineteenColumnWitness
  exact ⟨c, (graphPacking_strip_iff c).mpr hc, hm⟩

/-- The reflected witness has five columns on the left and six on the right. -/
theorem nineteenColumnReflected_graph :
    ∃ c : Vertex 19 → Nat, GraphPacking (stripEdge 19) c ∧
      ∀ v, 5 ≤ v.1.val → v.1.val < 13 → c v ≠ 9 := by
  obtain ⟨c, hc, hm⟩ := nineteenColumnWitness
  let rev (v : Vertex 19) : Vertex 19 := (⟨18 - v.1.val, by omega⟩, v.2)
  have hinv (v : Vertex 19) : rev (rev v) = v := by
    apply Prod.ext
    · apply Fin.ext
      have := v.1.isLt
      change 18 - (18 - v.1.val) = v.1.val
      omega
    · rfl
  have hd (u v : Vertex 19) : stripDist (rev u) (rev v) = stripDist u v := by
    have := u.1.isLt
    have := v.1.isLt
    simp only [stripDist, rev, gap]
    omega
  refine ⟨fun v => c (rev v), (graphPacking_strip_iff _).mpr ⟨fun v => hc.1 _, ?_⟩, ?_⟩
  · intro u v huv he
    have hne : rev u ≠ rev v := fun h => huv (by simpa only [hinv] using congrArg rev h)
    exact hd u v ▸ hc.2 _ _ hne he
  · intro v hlo hhi
    exact hm (rev v) (by change 6 ≤ 18 - v.1.val; omega) (by change 18 - v.1.val < 14; omega)

/-- A nine forces a nine eight columns forward in the opposite row, from any column. -/
theorem next_nine_graph {q : Nat} (hq : 10 ≤ q) {c : Vertex q → Nat}
    (hc : GraphPacking (torusEdge q) c) (j : Nat) (r : Fin 4)
    (hn : c (point hq j r) = 9) : c (point hq (j+8) (opposite r)) = 9 := by
  have hn' : c (point hq (j+q) r) = 9 := by simpa [point] using hn
  have hs := next_nine windowHasNine hq ((graphPacking_torus_iff c).mp hc)
    (j := j+q) (by omega) r hn'
  rw [show j+q+8 = j+8+q by omega] at hs
  simpa [point] using hs

/-- Main theorem for the Cartesian product of the two cycle graphs. -/
theorem sixteen_dvd_of_torus_nine {q : Nat} (hq : 10 ≤ q)
    (h : ∃ c : Vertex q → Nat, GraphPacking (torusEdge q) c) : 16 ∣ q := by
  obtain ⟨c,hc⟩ := h
  exact sixteen_dvd_of_packing hq c ((graphPacking_torus_iff c).mp hc)

/-- The necessary divisibility condition is attained at q = 16. -/
theorem sixteenColumnExample_graph : ∃ c : Vertex 16 → Nat, GraphPacking (torusEdge 16) c :=
  ⟨example16, (graphPacking_torus_iff _).mpr example16_packing⟩

end FourRow
