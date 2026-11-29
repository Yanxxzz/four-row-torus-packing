import FourRow.Geometry

/-! The passage to arbitrary circumference uses no enumeration. We work with
    nonnegative lifted column indices, starting far enough from zero to fit a window. -/
namespace FourRow

abbrev WindowHasNine := ∀ (c : Vertex 20 → Nat), Packing stripDist c →
  ∃ v, Middle v ∧ c v = 9

def point {q : Nat} (hq : 10 ≤ q) (t : Nat) (r : Fin 4) : Vertex q :=
  (⟨t % q, Nat.mod_lt _ (by omega)⟩, r)

private theorem arc {q : Nat} (hq : 0 < q) (a h : Nat) (hh : h < q) :
    cyclicGap q (a % q) ((a+h) % q) ≤ h ∧
      (0 < h → a % q ≠ (a+h) % q) := by
  have ha := Nat.mod_lt a hq
  rw [Nat.add_mod, Nat.mod_eq_of_lt hh]
  by_cases h₀ : a % q + h < q
  · rw [Nat.mod_eq_of_lt h₀]
    unfold cyclicGap gap
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : q ≤ a % q + h),
        Nat.mod_eq_of_lt (by omega : a % q + h - q < q)]
    unfold cyclicGap gap
    omega

private theorem forward {q : Nat} (hq : 10 ≤ q) {c : Vertex q → Nat}
    (hc : Packing torusDist c) (j h : Nat) (r s : Fin 4) (hh : h < q)
    (hd : 0 < h ∨ r ≠ s) (he : c (point hq j r) = c (point hq (j+h) s)) :
    c (point hq j r) < h + cyclicGap 4 r.val s.val := by
  have ha := arc (by omega : 0 < q) j h hh
  have hn : point hq j r ≠ point hq (j+h) s := by
    intro e
    rcases hd with hpos | hrs
    · exact ha.2 hpos (congrArg (fun v : Vertex q => v.1.val) e)
    · exact hrs (congrArg Prod.snd e)
  have ht := hc.2 _ _ hn he
  change c (point hq j r) < cyclicGap q (j%q) ((j+h)%q) + cyclicGap 4 r.val s.val at ht
  omega

private theorem stripDist_comm {n} (u v : Vertex n) : stripDist u v = stripDist v u := by
  simp only [stripDist, cyclicGap, gap]
  omega

/-- Restrict a lifted torus coloring to an arbitrary twenty-column strip. -/
theorem liftedWindow_packing {q : Nat} (hq : 10 ≤ q) {c : Vertex q → Nat}
    (hc : Packing torusDist c) (base : Nat) :
    Packing stripDist (fun v : Vertex 20 => c (point hq (base+v.1.val) v.2)) := by
  let w := fun v : Vertex 20 => c (point hq (base+v.1.val) v.2)
  have ordered (u v : Vertex 20) (huv : u.1.val ≤ v.1.val) (hne : u ≠ v)
      (he : w u = w v) : w u < stripDist u v := by
    let h := v.1.val - u.1.val
    have hs : base+u.1.val+h = base+v.1.val := by dsimp [h]; omega
    have hd : stripDist u v = h + cyclicGap 4 u.2.val v.2.val := by
      unfold stripDist gap h
      omega
    rw [hd]
    by_cases hshort : h < 10
    · have hdiff : 0 < h ∨ u.2 ≠ v.2 := by
        by_cases hh : 0 < h
        · exact Or.inl hh
        · exact Or.inr fun e => hne (Prod.ext (Fin.ext (by dsimp [h] at hh; omega)) e)
      apply forward hq hc (base+u.1.val) h u.2 v.2 (by omega) hdiff
      simpa only [hs] using he
    · have hp := (hc.1 (point hq (base+u.1.val) u.2)).2
      change w u ≤ 9 at hp
      omega
  refine ⟨fun v => hc.1 _, ?_⟩
  intro u v hne he
  change w u = w v at he
  change w u < stripDist u v
  by_cases h : u.1.val ≤ v.1.val
  · exact ordered u v h hne he
  · rw [he, stripDist_comm]
    exact ordered v u (by omega) (Ne.symm hne) he.symm

/-- A nine eight columns later is forced into the opposite row. -/
theorem next_nine (hw : WindowHasNine) {q : Nat} (hq : 10 ≤ q)
    {c : Vertex q → Nat} (hc : Packing torusDist c) {j : Nat} (hj : 6 ≤ j)
    (r : Fin 4) (hn : c (point hq j r) = 9) :
    c (point hq (j+8) (opposite r)) = 9 := by
  let base := j - 5
  obtain ⟨v, hv, hn'⟩ := hw _ (liftedWindow_packing hq hc base)
  change c (point hq (base+v.1.val) v.2) = 9 at hn'
  change 6 ≤ v.1.val ∧ v.1.val < 14 at hv
  let h := base+v.1.val-j
  have hb : j+h = base+v.1.val := by dsimp [h,base]; omega
  have hh : 0 < h ∧ h ≤ 8 := by dsimp [h,base]; omega
  have he : c (point hq j r) = c (point hq (j+h) v.2) := by rw [hb, hn, hn']
  have hd := forward hq hc j h r v.2 (by omega) (Or.inl hh.1) he
  rw [hn] at hd
  have hr := row_le_two r v.2
  have h8 : h = 8 := by omega
  rw [h8] at hd hb
  have hvrow := opposite_of_separated r v.2 hd
  simpa only [← hb, hvrow] using hn'

private theorem same_row_gap {q : Nat} (hq : 10 ≤ q) {c : Vertex q → Nat}
    (hc : Packing torusDist c) (j h : Nat) (r : Fin 4)
    (hs : 0 < h ∧ h ≤ 9) (ha : c (point hq j r) = 9)
    (hb : c (point hq (j+h) r) = 9) : False := by
  have hd := forward hq hc j h r r (by omega) (Or.inl hs.1) (ha.trans hb.symm)
  simp [ha, cyclicGap, gap] at hd
  omega

theorem period_from_window (hw : WindowHasNine) {q : Nat} (hq : 10 ≤ q)
    (c : Vertex q → Nat) (hc : Packing torusDist c) : 16 ∣ q := by
  obtain ⟨v, hv, hn⟩ := hw _ (liftedWindow_packing hq hc 0)
  let j := v.1.val
  let r := v.2
  have hj : 6 ≤ j := hv.1
  have h0 : c (point hq j r) = 9 := by simpa [j,r] using hn
  have repeat16 (n : Nat) : c (point hq (j+16*n) r) = 9 := by
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      have h1 := next_nine hw hq hc (by omega) r ih
      have h2 := next_nine hw hq hc (by omega) (opposite r) h1
      rw [opposite_involutive] at h2
      have ht : j + 16*n + 8 + 8 = j + 16*(n+1) := by omega
      rwa [ht] at h2
  have hp : c (point hq (j+q) r) = 9 := by simpa [point] using h0
  let a := j+16*(q/16)
  let h := q%16
  have splitq : a+h=j+q := by dsimp [a,h]; omega
  have hl : c (point hq a r) = 9 := repeat16 (q/16)
  have hr : c (point hq (a+16) r) = 9 := by
    have ht : a+16 = j+16*(q/16+1) := by dsimp [a]; omega
    rw [ht]
    exact repeat16 _
  have hz : h = 0 := by
    apply Classical.byContradiction
    intro hc0
    by_cases small : h ≤ 8
    · exact same_row_gap hq hc a h r (by omega) hl (splitq.symm ▸ hp)
    · have hh : h < 16 := Nat.mod_lt _ (by decide)
      have he : j+q+(16-h)=a+16 := by omega
      exact same_row_gap hq hc (j+q) (16-h) r (by omega) hp (he.symm ▸ hr)
  exact Nat.dvd_of_mod_eq_zero hz

end FourRow
