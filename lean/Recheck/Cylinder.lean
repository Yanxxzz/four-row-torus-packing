import FourRow

namespace FourRow

abbrev CylinderVertex := Int × Fin 4

/-- Columns run along the integer line. Rows are adjacent on the four-cycle. -/
def cylinderEdge (u v : CylinderVertex) : Prop :=
  ((u.1 + 1 = v.1 ∨ v.1 + 1 = u.1) ∧ u.2 = v.2) ∨ (u.1 = v.1 ∧ cycleEdge u.2 v.2)

private def embed {n : Nat} (a : Int) (v : Vertex n) : CylinderVertex := (a + v.1.val, v.2)

/-- Restriction to any translated finite strip preserves the metric packing inequalities. -/
theorem cylinder_strip_packing {n : Nat} (c : CylinderVertex → Nat) (hc : GraphPacking cylinderEdge c)
    (a : Int) : Packing stripDist (fun v : Vertex n => c (a + v.1.val, v.2)) := by
  change Packing stripDist (fun v : Vertex n => c (embed a v))
  apply (graphPacking_strip_iff _).mp
  refine ⟨fun v => hc.1 _, ?_⟩
  intro u v huv he n w
  have inj : embed a u ≠ embed a v := by
    intro h
    have hcol := congrArg Prod.fst h
    change a + (u.1.val : Int) = a + v.1.val at hcol
    exact huv (Prod.ext (Fin.ext (by omega)) (congrArg (fun p : CylinderVertex => p.2) h))
  apply hc.2 _ _ inj he n
  apply w.liftMap (embed a)
  intro x y h
  rcases h with ⟨h, hr⟩ | ⟨h, hr⟩
  · refine Or.inl ⟨?_, hr⟩
    rcases h with h | h
    · left; change a + (x.1.val : Int) + 1 = a + y.1.val; omega
    · right; change a + (y.1.val : Int) + 1 = a + x.1.val; omega
  · exact Or.inr ⟨by simp [embed, h], hr⟩

private theorem window_on_cylinder (c : CylinderVertex → Nat) (hc : GraphPacking cylinderEdge c)
    (a : Int) : Packing stripDist (fun v : Vertex 20 => c (embed a v)) :=
  cylinder_strip_packing c hc a

/-- Every eight consecutive integer columns contain exactly one vertex labeled nine. -/
theorem cylinder_eight (c : CylinderVertex → Nat) (hc : GraphPacking cylinderEdge c) (a : Int) :
    ∃ u, (a ≤ u.1 ∧ u.1 < a + 8 ∧ c u = 9) ∧
      ∀ v, a ≤ v.1 → v.1 < a + 8 → c v = 9 → v = u := by
  let b := a - 6
  obtain ⟨u, ⟨hm, h9⟩, unique⟩ := twentyColumnWindow _ (window_on_cylinder c hc b)
  change 6 ≤ u.1.val ∧ u.1.val < 14 at hm
  refine ⟨embed b u, ⟨?_, ?_, h9⟩, ?_⟩
  · change a ≤ a - 6 + (u.1.val : Int); omega
  · change a - 6 + (u.1.val : Int) < a + 8; omega
  · intro v lo hi hv
    let t : Vertex 20 := (⟨(v.1-b).toNat, by dsimp [b]; omega⟩, v.2)
    have hpos : embed b t = v := by
      apply Prod.ext
      · change b + ((v.1-b).toNat : Int) = v.1
        dsimp [b]; omega
      · rfl
    have hmid : Middle t := by change 6 ≤ (v.1-(a-6)).toNat ∧ (v.1-(a-6)).toNat < 14; omega
    have hum := unique t hmid (by change c (embed b t) = 9; rwa [hpos])
    exact hpos.symm.trans (congrArg (embed b) hum)

private theorem near_nines (c : CylinderVertex → Nat) (hc : GraphPacking cylinderEdge c)
    {j k : Int} {r s : Fin 4} (hlo : j < k) (hhi : k ≤ j+8)
    (hj : c (j,r) = 9) (hk : c (k,s) = 9) : k = j+8 ∧ s = opposite r := by
  let i : Fin 20 := ⟨(k-j).toNat, by omega⟩
  have he : embed j (i,s) = (k,s) := by
    apply Prod.ext
    · change j + ((k-j).toNat : Int) = k; omega
    · rfl
  have h0 : embed j ((0 : Fin 20),r) = (j,r) := by simp [embed]
  have hne : ((0 : Fin 20),r) ≠ (i,s) := by
    intro h
    have := congrArg (fun v : Vertex 20 => v.1.val) h
    change 0 = (k-j).toNat at this; omega
  have hd := (window_on_cylinder c hc j).2 _ _ hne (by
    change c (embed j (0,r)) = c (embed j (i,s))
    rw [h0, he, hj, hk])
  change c (embed j ((0 : Fin 20),r)) < stripDist ((0 : Fin 20),r) (i,s) at hd
  rw [h0, hj] at hd
  change 9 < (0-(k-j).toNat + ((k-j).toNat-0)) + cyclicGap 4 r.val s.val at hd
  simp only [Nat.zero_sub, Nat.sub_zero, Nat.zero_add] at hd
  have hrow := row_le_two r s
  exact ⟨by omega, opposite_of_separated r s (by omega)⟩

theorem cylinder_shift_eight (c : CylinderVertex → Nat) (hc : GraphPacking cylinderEdge c)
    (j : Int) (r : Fin 4) : c (j,r) = 9 ↔ c (j+8,opposite r) = 9 := by
  constructor
  · intro h
    obtain ⟨p, ⟨lo, hi, hp⟩, _⟩ := cylinder_eight c hc (j+1)
    obtain ⟨hcol, hrow⟩ := near_nines c hc (j := j) (k := p.1) (by omega) (by omega) h hp
    exact (Prod.ext hcol hrow : p = (j+8,opposite r)) ▸ hp
  · intro h
    obtain ⟨p, ⟨lo, hi, hp⟩, _⟩ := cylinder_eight c hc j
    obtain ⟨hcol, hrow⟩ := near_nines c hc (j := p.1) (k := j+8) (by omega) (by omega) hp h
    have hr : p.2 = r := by simpa only [opposite_involutive] using congrArg opposite hrow.symm
    exact (Prod.ext (by omega) hr : p = (j,r)) ▸ hp

private theorem shift_multiples (P : Int → Prop) (period : ∀ j, P j ↔ P (j+16))
    (a n : Int) : P a ↔ P (a+16*n) := by
  have natShift (x : Int) (m : Nat) : P x ↔ P (x+16*(m : Int)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have he : x+16*(m : Int)+16 = x+16*((m+1 : Nat) : Int) := by omega
      exact he ▸ (ih.trans (period _))
  cases n with
  | ofNat m => exact natShift a m
  | negSucc m =>
    have h := natShift (a + 16*Int.negSucc m) (m+1)
    have he : a + 16*Int.negSucc m + 16*((m+1 : Nat) : Int) = a := by omega
    rw [he] at h
    exact h.symm

private theorem offset_rows (t j : Int) (r s : Fin 4) :
    (((j-t)%16 = 0 ∧ s = r) ∨ ((j-t)%16 = 8 ∧ s = opposite r)) ↔
      ∃ n : Int, j = t+8*n ∧ (s.val : Int) = ((r.val : Int)+2*n)%4 := by
  have hr := r.isLt
  have hs := s.isLt
  constructor
  · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩)
    · exact ⟨(j-t)/8, by omega, by omega⟩
    · refine ⟨(j-t)/8, by omega, ?_⟩
      change (((r.val+2)%4 : Nat) : Int) = ((r.val : Int)+2*((j-t)/8))%4
      omega
  · rintro ⟨n, hj, hrow⟩
    by_cases h : n%2 = 0
    · exact Or.inl ⟨by omega, Fin.ext (by omega)⟩
    · refine Or.inr ⟨by omega, Fin.ext ?_⟩
      change s.val = (r.val+2)%4; omega

/-- The full location formula in the paper, for every coloring of the two-way infinite
    cylinder. Coordinates in Lean are (column,row), and the parameter ranges over ℤ. -/
theorem cylinder_nine_positions (c : CylinderVertex → Nat) (hc : GraphPacking cylinderEdge c) :
    ∃ (t : Fin 8) (r : Fin 4), ∀ (j : Int) (s : Fin 4),
      c (j,s) = 9 ↔ ∃ n : Int, j = (t.val : Int)+8*n ∧ (s.val : Int) = ((r.val : Int)+2*n)%4 := by
  obtain ⟨⟨t, r⟩, ⟨hlo, hhi, h0⟩, _⟩ := cylinder_eight c hc 0
  change 0 ≤ t at hlo
  change t < 0+8 at hhi
  have h8 := (cylinder_shift_eight c hc t r).mp h0
  have force {a j : Int} {u v : Fin 4} (ha : c (a,u)=9) (hl : a ≤ j) (hh : j < a+8)
      (hj : c (j,v)=9) : j=a ∧ v=u := by
    obtain ⟨p, _, unique⟩ := cylinder_eight c hc a
    have h := (unique (j,v) hl hh hj).trans (unique (a,u) (by simp) (by dsimp; omega) ha).symm
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  refine ⟨⟨t.toNat, by omega⟩, r, ?_⟩
  intro j s
  change c (j,s)=9 ↔ ∃ n : Int, j = (t.toNat : Int)+8*n ∧ (s.val : Int) = ((r.val : Int)+2*n)%4
  rw [show (t.toNat : Int) = t by omega, ← offset_rows]
  have period (a : Int) : c (a,s)=9 ↔ c (a+16,s)=9 := by
    have h := (cylinder_shift_eight c hc a s).trans (cylinder_shift_eight c hc (a+8) (opposite s))
    simpa only [opposite_involutive, show a+8+8=a+16 by omega] using h
  let d := (j-t)%16
  have hd : 0 ≤ d ∧ d < 16 := by dsimp [d]; omega
  have hshift := shift_multiples (fun x => c (x,s)=9) period (t+d) ((j-t)/16)
  have he : t+d+16*((j-t)/16) = j := by dsimp [d]; omega
  rw [he] at hshift
  change c (j,s)=9 ↔ (d=0 ∧ s=r) ∨ (d=8 ∧ s=opposite r)
  rw [← hshift]
  constructor
  · intro hj
    by_cases h : d < 8
    · obtain ⟨hx, hy⟩ := force h0 (j := t+d) (by omega) (by omega) hj
      exact Or.inl ⟨by omega, hy⟩
    · obtain ⟨hx, hy⟩ := force h8 (j := t+d) (by omega) (by omega) hj
      exact Or.inr ⟨by omega, hy⟩
  · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩)
    · simpa only [h, Int.add_zero] using h0
    · simpa only [h] using h8

end FourRow
