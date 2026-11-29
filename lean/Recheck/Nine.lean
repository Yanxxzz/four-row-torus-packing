import FourRow

namespace FourRow

/-- Packing colorings with an arbitrary palette bound, in terms of graph walks. -/
def GraphPackingK {V : Type} (k : Nat) (edge : V → V → Prop) (c : V → Nat) : Prop :=
  (∀ v, 1 ≤ c v ∧ c v ≤ k) ∧
  ∀ u v, u ≠ v → c u = c v → ∀ n, Walk edge n u v → c u < n

def Admits (q k : Nat) : Prop := ∃ c : Vertex q → Nat, GraphPackingK k (torusEdge q) c

/-- The proposed number is attained and is least among all admissible palettes. -/
def ExactNumber (q k : Nat) : Prop := Admits q k ∧ ∀ m, Admits q m → k ≤ m

theorem GraphPackingK.mono {V : Type} {e : V → V → Prop} {c : V → Nat} {a b : Nat}
    (h : GraphPackingK a e c) (hab : a ≤ b) : GraphPackingK b e c :=
  ⟨fun v => ⟨(h.1 v).1, Nat.le_trans (h.1 v).2 hab⟩, h.2⟩

theorem nine_palette_used {q : Nat} (hq : 10 ≤ q) {c : Vertex q → Nat}
    (hc : GraphPacking (torusEdge q) c) : ∃ v, c v = 9 := by
  have hw := liftedWindow_packing hq ((graphPacking_torus_iff c).mp hc) 0
  obtain ⟨v, hv, _⟩ := twentyColumnWindow _ hw
  exact ⟨point hq (0 + v.1.val) v.2, hv.2⟩

theorem nine_lower_bound {q k : Nat} (hq : 10 ≤ q) (h : Admits q k) : 9 ≤ k := by
  obtain ⟨c, hc⟩ := h
  by_cases hk : k ≤ 9
  · obtain ⟨v, hv⟩ := nine_palette_used hq (hc.mono hk)
    have := (hc.1 v).2
    omega
  · omega

private def reduce16 {q : Nat} (v : Vertex q) : Vertex 16 :=
  (⟨v.1.val % 16, Nat.mod_lt _ (by decide)⟩, v.2)

private theorem reduce_edge {q : Nat} (hq : 16 ∣ q) {u v : Vertex q}
    (e : torusEdge q u v) : torusEdge 16 (reduce16 u) (reduce16 v) := by
  obtain ⟨m, hm⟩ := hq
  rcases e with ⟨hx, hr⟩ | ⟨hx, hr⟩
  · refine Or.inl ⟨?_, hr⟩
    change cycleEdge _ _ at hx
    rcases hx with (h | h) | h | h <;>
      simp only [cycleEdge, lineEdge, reduce16] <;> omega
  · exact Or.inr ⟨by simp [reduce16, hx], hr⟩

/-- Different vertices in one fibre are at torus distance at least sixteen. -/
private theorem fibre_separation {q : Nat} (hq : 16 ∣ q) {u v : Vertex q}
    (hne : u ≠ v) (he : reduce16 u = reduce16 v) : 16 ≤ torusDist u v := by
  obtain ⟨m, hm⟩ := hq
  have hr : u.2 = v.2 := congrArg (fun p : Vertex 16 => p.2) he
  have hv : u.1.val % 16 = v.1.val % 16 := congrArg (fun p : Vertex 16 => p.1.val) he
  have hd : u.1.val ≠ v.1.val := fun h => hne (Prod.ext (Fin.ext h) hr)
  have hu := u.1.isLt
  have hw := v.1.isLt
  unfold torusDist cyclicGap gap
  omega

theorem nine_of_multiple_sixteen {q : Nat} (hq : 16 ∣ q) : Admits q 9 := by
  obtain ⟨b, hb⟩ := sixteenColumnExample_graph
  refine ⟨fun v => b (reduce16 v), fun v => hb.1 _, ?_⟩
  intro u v hne hcol n p
  by_cases he : reduce16 u = reduce16 v
  · have hf := fibre_separation hq hne he
    have hp := torus_metric_le_walk p
    have hbnd := (hb.1 (reduce16 u)).2
    change b (reduce16 u) < n
    omega
  · exact hb.2 _ _ he hcol n (p.liftMap reduce16 (reduce_edge hq))

/-- For every circumference at least ten, nine colors suffice precisely at multiples of sixteen. -/
theorem nine_iff_sixteen_dvd {q : Nat} (hq : 10 ≤ q) : Admits q 9 ↔ 16 ∣ q :=
  ⟨sixteen_dvd_of_torus_nine hq, nine_of_multiple_sixteen⟩

theorem exact_nine_iff_sixteen_dvd {q : Nat} (hq : 10 ≤ q) : ExactNumber q 9 ↔ 16 ∣ q :=
  ⟨fun h => (nine_iff_sixteen_dvd hq).mp h.1,
    fun h => ⟨nine_of_multiple_sixteen h, fun _ => nine_lower_bound hq⟩⟩

theorem ten_lower_of_not_sixteen {q k : Nat} (hq : 10 ≤ q) (hn : ¬16 ∣ q)
    (h : Admits q k) : 10 ≤ k := by
  obtain ⟨c, hc⟩ := h
  by_cases hk : k ≤ 9
  · exact False.elim (hn ((nine_iff_sixteen_dvd hq).mp ⟨c, hc.mono hk⟩))
  · omega

end FourRow
