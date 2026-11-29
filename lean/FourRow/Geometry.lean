import Std

/-! Vertices are (column, row). Colors are the integers 1 through 9. -/
namespace FourRow

abbrev Vertex (n : Nat) := Fin n × Fin 4

def gap (a b : Nat) : Nat := a - b + (b - a)

def cyclicGap (n a b : Nat) : Nat := min (gap a b) (n - gap a b)

def stripDist {n : Nat} (u v : Vertex n) : Nat :=
  gap u.1.val v.1.val + cyclicGap 4 u.2.val v.2.val

def torusDist {q : Nat} (u v : Vertex q) : Nat :=
  cyclicGap q u.1.val v.1.val + cyclicGap 4 u.2.val v.2.val

/-- The graph metric packing condition, with all nine labels available. -/
def Packing {V : Type} (dist : V → V → Nat) (c : V → Nat) : Prop :=
  (∀ v, 1 ≤ c v ∧ c v ≤ 9) ∧
  ∀ u v, u ≠ v → c u = c v → c u < dist u v

def Middle (v : Vertex 20) : Prop := 6 ≤ v.1.val ∧ v.1.val < 14

instance (v : Vertex 20) : Decidable (Middle v) :=
  inferInstanceAs (Decidable (6 ≤ v.1.val ∧ v.1.val < 14))

theorem row_le_two (r s : Fin 4) : cyclicGap 4 r.val s.val ≤ 2 := by
  have := r.isLt
  have := s.isLt
  simp [cyclicGap, gap]
  omega

theorem middle_dist_le (u v : Vertex 20) (hu : Middle u) (hv : Middle v) :
    stripDist u v ≤ 9 := by
  have hr := row_le_two u.2 v.2
  unfold Middle at hu hv
  unfold stripDist gap
  omega

def opposite (r : Fin 4) : Fin 4 := ⟨(r.val + 2) % 4, Nat.mod_lt _ (by decide)⟩

theorem opposite_involutive (r : Fin 4) : opposite (opposite r) = r := by
  apply Fin.ext
  have := r.isLt
  simp [opposite]
  omega

theorem opposite_ne (r : Fin 4) : opposite r ≠ r := by
  intro h
  have he := congrArg Fin.val h
  change (r.val + 2) % 4 = r.val at he
  omega

theorem opposite_of_separated (r s : Fin 4)
    (h : 9 < 8 + cyclicGap 4 r.val s.val) : s = opposite r := by
  apply Fin.ext
  have := r.isLt
  have := s.isLt
  unfold cyclicGap gap at h
  change s.val = (r.val + 2) % 4
  omega

end FourRow
