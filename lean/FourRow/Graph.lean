import FourRow.Geometry

/-! A graph-theoretic interface. A color-i class has every walk between distinct
    members longer than i. We verify the coordinate distances from the edges. -/
namespace FourRow

def lineEdge {n} (x y : Fin n) : Prop := x.val+1=y.val ∨ y.val+1=x.val
def cycleEdge {n} (x y : Fin n) : Prop :=
  lineEdge x y ∨ (x.val=0 ∧ y.val+1=n) ∨ (y.val=0 ∧ x.val+1=n)

def productEdge {n} (horizontal : Fin n → Fin n → Prop) (u v : Vertex n) : Prop :=
  (horizontal u.1 v.1 ∧ u.2=v.2) ∨ (u.1=v.1 ∧ cycleEdge u.2 v.2)

abbrev torusEdge (q : Nat) := @productEdge q cycleEdge
abbrev stripEdge (n : Nat) := @productEdge n lineEdge

inductive Walk {V : Type} (edge : V → V → Prop) : Nat → V → V → Prop where
  | nil (v) : Walk edge 0 v v
  | snoc {n u v w} : Walk edge n u v → edge v w → Walk edge (n+1) u w

namespace Walk

theorem join {V : Type} {e : V → V → Prop} {n m u v w}
    (a : Walk e n u v) (b : Walk e m v w) : Walk e (n+m) u w := by
  induction b with
  | nil => exact a
  | snoc _ edge ih => exact .snoc (ih a) edge

theorem rev {V : Type} {e : V → V → Prop} (sym : ∀ {x y}, e x y → e y x)
    {n u v} (p : Walk e n u v) : Walk e n v u := by
  induction p with
  | nil => exact .nil _
  | @snoc n u v w _ edge ih =>
    have one : Walk e 1 w v := .snoc (.nil _) (sym edge)
    simpa [Nat.add_comm] using join one ih

theorem liftMap {V W : Type} {e : V → V → Prop} {f : W → W → Prop}
    (g : V → W) (hg : ∀ {x y}, e x y → f (g x) (g y)) {n u v}
    (p : Walk e n u v) : Walk f n (g u) (g v) := by
  induction p with
  | nil => exact .nil _
  | snoc _ edge ih => exact .snoc ih (hg edge)

end Walk

def GraphPacking {V : Type} (edge : V → V → Prop) (c : V → Nat) : Prop :=
  (∀ u, 1 ≤ c u ∧ c u ≤ 9) ∧
    ∀ u v, u ≠ v → c u = c v → ∀ length, Walk edge length u v → c u < length

private theorem line_sym {n} {x y : Fin n} (h : lineEdge x y) : lineEdge y x := h.elim Or.inr Or.inl
private theorem cycle_sym {n} {x y : Fin n} (h : cycleEdge x y) : cycleEdge y x := by
  rcases h with h|h|h
  · exact Or.inl (line_sym h)
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

private theorem line_right {n} (x : Fin n) (k : Nat) (h : x.val+k<n) :
    Walk lineEdge k x ⟨x.val+k,h⟩ := by
  induction k with
  | zero => exact .nil _
  | succ k ih => exact .snoc (ih (by omega)) (Or.inl rfl)

private theorem line_walk {n} (x y : Fin n) : Walk lineEdge (gap x.val y.val) x y := by
  have ordered (a b : Fin n) (h : a.val ≤ b.val) :
      Walk lineEdge (b.val-a.val) a b := by
    have hb := b.isLt
    have he : a.val + (b.val-a.val) = b.val := by omega
    have hlt : a.val+(b.val-a.val) < n := by omega
    have hw := line_right a (b.val-a.val) hlt
    rw [show (⟨a.val+(b.val-a.val),hlt⟩ : Fin n)=b from Fin.ext he] at hw
    exact hw
  by_cases h : x.val ≤ y.val
  · simpa [gap,Nat.sub_eq_zero_of_le h] using ordered x y h
  · have h' : y.val ≤ x.val := by omega
    simpa [gap,Nat.sub_eq_zero_of_le h'] using (ordered y x h').rev line_sym

private def advance {n} (x : Fin n) (k : Nat) : Fin n :=
  ⟨(x.val+k)%n, Nat.mod_lt _ (by have := x.isLt; omega)⟩

private theorem cw {n} (x : Fin n) (k : Nat) : Walk cycleEdge k x (advance x k) := by
  induction k with
  | zero =>
    have h : advance x 0 = x := Fin.ext (by simp [advance,Nat.mod_eq_of_lt x.isLt])
    rw [h]; exact .nil _
  | succ k ih =>
    apply Walk.snoc ih
    let a := (x.val+k)%n
    have ha : a<n := Nat.mod_lt _ (by have := x.isLt; omega)
    have hn : (advance x (k+1)).val=(a+1)%n := by
      change (x.val+(k+1))%n=(((x.val+k)%n)+1)%n
      rw [← Nat.add_assoc, Nat.mod_add_mod]
    change (a+1=(advance x (k+1)).val ∨ (advance x (k+1)).val+1=a) ∨
      (a=0 ∧ (advance x (k+1)).val+1=n) ∨ ((advance x (k+1)).val=0 ∧ a+1=n)
    rw [hn]
    by_cases hb : a+1<n
    · exact Or.inl (Or.inl (Nat.mod_eq_of_lt hb).symm)
    · have he : a+1=n := by omega
      exact Or.inr (Or.inr ⟨by rw [he,Nat.mod_self], he⟩)

private theorem cycle_walk {n} (x y : Fin n) : Walk cycleEdge (cyclicGap n x.val y.val) x y := by
  have ordered (a b : Fin n) (h : a.val ≤ b.val) :
      Walk cycleEdge (cyclicGap n a.val b.val) a b := by
    let g := b.val-a.val
    have ha := a.isLt
    have hb := b.isLt
    have hg : gap a.val b.val = g := by simp [gap,g,Nat.sub_eq_zero_of_le h]
    unfold cyclicGap
    rw [hg]
    by_cases short : g ≤ n-g
    · rw [Nat.min_eq_left short]
      have he : advance a g=b := Fin.ext (by
        change (a.val+g)%n=b.val
        have h' : a.val+g=b.val := by dsimp [g]; omega
        rw [h',Nat.mod_eq_of_lt hb])
      exact he ▸ cw a g
    · rw [Nat.min_eq_right (by omega)]
      have he : advance b (n-g)=a := Fin.ext (by
        change (b.val+(n-g))%n=a.val
        have h' : b.val+(n-g)=a.val+n := by dsimp [g]; omega
        rw [h',Nat.add_mod_right,Nat.mod_eq_of_lt ha])
      exact (he ▸ cw b (n-g)).rev cycle_sym
  by_cases h : x.val ≤ y.val
  · exact ordered x y h
  · have he : cyclicGap n x.val y.val = cyclicGap n y.val x.val := by
      simp only [cyclicGap, gap]; omega
    rw [he]; exact (ordered y x (by omega)).rev cycle_sym

private theorem product_walk {n} {horiz : Fin n → Fin n → Prop}
    (u v : Vertex n) {d} (hw : Walk horiz d u.1 v.1) :
    Walk (productEdge horiz) (d + cyclicGap 4 u.2.val v.2.val) u v :=
  (hw.liftMap (fun j => (j,u.2)) (fun h => Or.inl ⟨h,rfl⟩)).join
    ((cycle_walk u.2 v.2).liftMap (fun r => (v.1,r)) (fun h => Or.inr ⟨rfl,h⟩))

theorem torus_metric_walk {q} (u v : Vertex q) : Walk (torusEdge q) (torusDist u v) u v :=
  product_walk u v (cycle_walk _ _)

theorem strip_metric_walk {n} (u v : Vertex n) : Walk (stripEdge n) (stripDist u v) u v :=
  product_walk u v (line_walk _ _)

private theorem line_step {n} (a b c : Fin n) (h : lineEdge b c) :
    gap a.val c.val ≤ gap a.val b.val + 1 := by
  rcases h with h|h <;> unfold gap <;> omega

private theorem cycle_step {n} (a b c : Fin n) (h : cycleEdge b c) :
    cyclicGap n a.val c.val ≤ cyclicGap n a.val b.val + 1 := by
  have := a.isLt
  have := b.isLt
  have := c.isLt
  rcases h with (h|h)|h|h <;> unfold cyclicGap gap <;> omega

theorem torus_metric_le_walk {q k} {u v : Vertex q} (p : Walk (torusEdge q) k u v) :
    torusDist u v ≤ k := by
  induction p with
  | nil => simp [torusDist, cyclicGap, gap]
  | @snoc n u v w _ edge ih =>
    unfold torusDist at *
    rcases edge with ⟨h,e⟩ | ⟨e,h⟩
    · have hs := cycle_step u.1 _ _ h
      rw [← e]; omega
    · have hs := cycle_step u.2 _ _ h
      rw [← e]; omega

theorem strip_metric_le_walk {n k} {u v : Vertex n} (p : Walk (stripEdge n) k u v) :
    stripDist u v ≤ k := by
  induction p with
  | nil => simp [stripDist, cyclicGap, gap]
  | @snoc k u v w _ edge ih =>
    unfold stripDist at *
    rcases edge with ⟨h,e⟩ | ⟨e,h⟩
    · have hs := line_step u.1 _ _ h
      rw [← e]; omega
    · have hs := cycle_step u.2 _ _ h
      rw [← e]; omega

private theorem graph_iff_metric {V : Type} {edge : V → V → Prop} {d : V → V → Nat}
    (path : ∀ u v, Walk edge (d u v) u v)
    (bound : ∀ {k u v}, Walk edge k u v → d u v ≤ k) (c : V → Nat) :
    GraphPacking edge c ↔ Packing d c := by
  constructor
  · intro h
    exact ⟨h.1, fun u v hn he => h.2 u v hn he _ (path u v)⟩
  · intro h
    exact ⟨h.1, fun u v hn he _ w => Nat.lt_of_lt_of_le (h.2 u v hn he) (bound w)⟩

theorem graphPacking_torus_iff {q} (c : Vertex q → Nat) :
    GraphPacking (torusEdge q) c ↔ Packing torusDist c :=
  graph_iff_metric torus_metric_walk torus_metric_le_walk c

theorem graphPacking_strip_iff {n} (c : Vertex n → Nat) :
    GraphPacking (stripEdge n) c ↔ Packing stripDist c :=
  graph_iff_metric strip_metric_walk strip_metric_le_walk c

end FourRow
