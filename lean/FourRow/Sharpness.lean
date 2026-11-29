import FourRow.Geometry

namespace FourRow

/-- The entries are listed in column order, with the earliest column first. -/
def sharpColor (v : Vertex 19) : Nat :=
  let columns := #[2131,1518,3121,1714,2131,1915,3121,1416,2131,1517,
                   3121,1814,2131,1615,3121,1419,2131,1517,3121]
  (columns[v.1.val]! / 10^(3-v.2.val)) % 10

/-- A nineteen-column counterexample with margins six and five. -/
theorem nineteenColumnWitness :
    ∃ c : Vertex 19 → Nat, Packing stripDist c ∧
      ∀ v, 6 ≤ v.1.val → v.1.val < 14 → c v ≠ 9 := by
  have bounds : ∀ (j : Fin 19) (r : Fin 4),
      1 ≤ sharpColor (j,r) ∧ sharpColor (j,r) ≤ 9 := by decide
  have distances : ∀ (j : Fin 19) (r : Fin 4) (k : Fin 19) (s : Fin 4),
      (j,r) ≠ (k,s) → sharpColor (j,r) = sharpColor (k,s) →
        sharpColor (j,r) < stripDist (j,r) (k,s) := by
    set_option maxRecDepth 20000 in
    set_option maxHeartbeats 0 in decide
  have missing : ∀ (j : Fin 19) (r : Fin 4),
      6 ≤ j.val → j.val < 14 → sharpColor (j,r) ≠ 9 := by decide
  exact ⟨sharpColor, ⟨fun ⟨j,r⟩ => bounds j r, fun ⟨j,r⟩ ⟨k,s⟩ => distances j r k s⟩,
         fun ⟨j,r⟩ => missing j r⟩

/-- A torus coloring at the smallest circumference admitted by the divisibility theorem. -/
def example16 (v : Vertex 16) : Nat :=
  let columns := #[2131,1415,3121,1617,2131,1514,3121,1918,
                   2131,1415,3121,1617,2131,1514,3121,1819]
  (columns[v.1.val]! / 10^(3-v.2.val)) % 10

theorem example16_packing : Packing torusDist example16 := by
  have bounds : ∀ (j : Fin 16) (r : Fin 4),
      1 ≤ example16 (j,r) ∧ example16 (j,r) ≤ 9 := by decide
  have distances : ∀ (j : Fin 16) (r : Fin 4) (k : Fin 16) (s : Fin 4),
      (j,r) ≠ (k,s) → example16 (j,r) = example16 (k,s) →
        example16 (j,r) < torusDist (j,r) (k,s) := by
    set_option maxRecDepth 20000 in
    set_option maxHeartbeats 0 in decide
  exact ⟨fun ⟨j,r⟩ => bounds j r, fun ⟨j,r⟩ ⟨k,s⟩ => distances j r k s⟩

end FourRow
