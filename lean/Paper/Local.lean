import Recheck.Nine

namespace FourRow.Paper

abbrev Layout := Nat → Fin 4 → Nat
abbrev ringColor (a : Layout) {q : Nat} (v : Vertex q) := a v.1.val v.2
abbrev Valid (q k : Nat) (a : Layout) := GraphPackingK k (torusEdge q) (ringColor a)
abbrev rowDist (r s : Fin 4) := cyclicGap 4 r.val s.val

theorem metricK {q k : Nat} {c : Vertex q → Nat} (hc : GraphPackingK k (torusEdge q) c)
    (u v : Vertex q) (hn : u ≠ v) (he : c u = c v) : c u < torusDist u v :=
  hc.2 u v hn he _ (torus_metric_walk u v)

theorem row_comm (r s : Fin 4) : rowDist r s = rowDist s r := by
  unfold rowDist cyclicGap gap
  omega

theorem torus_comm {q} (u v : Vertex q) : torusDist u v = torusDist v u := by
  unfold torusDist cyclicGap gap
  omega

theorem arc_bound {q : Nat} (j h : Nat) (hj : j < q) (hh : h < q) :
    cyclicGap q j ((j+h)%q) ≤ h ∧ (0 < h → j ≠ (j+h)%q) := by
  by_cases hz : j+h < q
  · rw [Nat.mod_eq_of_lt hz]; unfold cyclicGap gap; omega
  · rw [Nat.mod_eq_sub_mod (by omega : q ≤ j+h), Nat.mod_eq_of_lt (by omega : j+h-q < q)]
    unfold cyclicGap gap; omega

theorem ring_forward {q k : Nat} {a : Layout} (hc : Valid q k a) {j h : Nat}
    (hj : j < q) (hh : h < q) (r s : Fin 4) (hd : 0 < h ∨ r ≠ s)
    (he : a j r = a ((j+h)%q) s) : a j r < h + rowDist r s := by
  let u : Vertex q := (⟨j,hj⟩,r)
  let v : Vertex q := (⟨(j+h)%q,Nat.mod_lt _ (by omega)⟩,s)
  have ha := arc_bound j h hj hh
  have hn : u ≠ v := by
    intro h'
    rcases hd with hpos | hrs
    · exact ha.2 hpos (congrArg (fun p : Vertex q => p.1.val) h')
    · exact hrs (congrArg (fun p : Vertex q => p.2) h')
  have bound := metricK hc u v hn he
  change a j r < cyclicGap q j ((j+h)%q) + rowDist r s at bound
  omega

/-- It suffices to check forward arcs of at most k columns, with distinct endpoints. -/
theorem ring_of_forward {q k : Nat} (a : Layout)
    (colors : ∀ j, j < q → ∀ r, 1 ≤ a j r ∧ a j r ≤ k)
    (test : ∀ j h, j < q → h < q → h ≤ k → ∀ r s, (0 < h ∨ r ≠ s) →
      a j r = a ((j+h)%q) s → a j r < h+rowDist r s) : Valid q k a := by
  have checked (j h : Nat) (hj : j < q) (hh : h < q) (r s : Fin 4)
      (hd : 0 < h ∨ r ≠ s) (he : a j r = a ((j+h)%q) s) : a j r < h+rowDist r s := by
    by_cases hk : h ≤ k
    · exact test j h hj hh hk r s hd he
    · have := (colors j hj r).2; omega
  have ordered (u v : Vertex q) (ho : u.1.val ≤ v.1.val) (hn : u ≠ v)
      (he : ringColor a u = ringColor a v) : ringColor a u < torusDist u v := by
    let h := v.1.val-u.1.val
    have hu := u.1.isLt
    have hv := v.1.isLt
    have hd : 0 < h ∨ u.2 ≠ v.2 := by
      by_cases hp : 0 < h
      · exact Or.inl hp
      · exact Or.inr fun e => hn (Prod.ext (Fin.ext (by dsimp [h] at hp; omega)) e)
    have hend : (u.1.val+h)%q = v.1.val := by
      rw [show u.1.val+h=v.1.val by dsimp [h]; omega, Nat.mod_eq_of_lt hv]
    have f := checked u.1.val h hu (by dsimp [h]; omega) u.2 v.2 hd (hend.symm ▸ he)
    change a u.1.val u.2 = a v.1.val v.2 at he
    change a u.1.val u.2 < min (gap u.1.val v.1.val) (q-gap u.1.val v.1.val) + rowDist u.2 v.2
    have hg : gap u.1.val v.1.val = h := by unfold gap h; omega
    rw [hg]
    by_cases hshort : h ≤ q-h
    · rwa [Nat.min_eq_left hshort]
    · have hend' : (v.1.val+(q-h))%q = u.1.val := by
        rw [show v.1.val+(q-h)=u.1.val+q by dsimp [h]; omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hu]
      have b := checked v.1.val (q-h) hv (by omega) v.2 u.2 (Or.inl (by dsimp [h]; omega))
        (hend'.symm ▸ he.symm)
      rw [row_comm v.2 u.2, ← he] at b
      rwa [Nat.min_eq_right (by omega)]
  refine ⟨fun v => colors _ v.1.isLt _, ?_⟩
  intro u v hn he n p
  apply Nat.lt_of_lt_of_le _ (torus_metric_le_walk p)
  by_cases ho : u.1.val ≤ v.1.val
  · exact ordered u v ho hn he
  · rw [he,torus_comm]; exact ordered v u (by omega) hn.symm he.symm

/-- A clockwise piece of a smaller graph gives a constraint on every pair of a
    lifted strip. Repeated columns represent distinct vertices only at separation ≥ q. -/
theorem lift_linear {q k : Nat} (hq : k < q) {a : Layout} (hc : Valid q k a)
    (j h : Nat) (r s : Fin 4) (hd : 0 < h ∨ r ≠ s)
    (he : a (j%q) r = a ((j+h)%q) s) : a (j%q) r < h+rowDist r s := by
  have hj := Nat.mod_lt j (by omega : 0 < q)
  by_cases hh : h < q
  · apply ring_forward hc hj hh r s hd
    simpa [Nat.mod_add_mod] using he
  · have hb := (hc.1 (⟨j%q,hj⟩,r)).2
    change a (j%q) r ≤ k at hb
    omega

end FourRow.Paper
