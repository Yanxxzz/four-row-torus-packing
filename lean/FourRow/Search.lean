import FourRow.Geometry

/-! A one-way correctness proof for the finite search: every legal counterexample
    supplies a surviving branch. States are bit sets of excluded (vertex,label) pairs. -/
namespace FourRow.Search

abbrev Site := Vertex 20

def sites : List Site :=
  (List.finRange 20).flatMap fun j => (List.finRange 4).map fun r => (j,r)

def key (v : Site) (i : Nat) : Nat := 9 * (4 * v.1.val + v.2.val) + i

theorem key_injective (u v : Site) {i j : Nat}
    (hi : 1 ≤ i ∧ i ≤ 9) (hj : 1 ≤ j ∧ j ≤ 9) (h : key u i = key v j) :
    u = v ∧ i = j := by
  unfold key at h
  have hu := u.2.isLt
  have hv := v.2.isLt
  have h₁ : u.1.val = v.1.val := by omega
  have h₂ : u.2.val = v.2.val := by omega
  exact ⟨Prod.ext (Fin.ext h₁) (Fin.ext h₂), by omega⟩

/-- The mask excludes only a *different* site with the same label too close to p. -/
def blocked (p : Site) (i : Nat) : List Site → Nat
  | [] => 0
  | v :: vs => if v ≠ p ∧ stripDist p v ≤ i then
      2 ^ key v i ||| blocked p i vs else blocked p i vs

theorem blocked_safe (c : Site → Nat) (hc : Packing stripDist c) (u v : Site)
    (xs : List Site) : (blocked u (c u) xs).testBit (key v (c v)) = false := by
  induction xs with
  | nil => simp [blocked]
  | cons w ws ih =>
    simp only [blocked]
    split
    next h =>
      have hn : key w (c u) ≠ key v (c v) := by
        intro he
        obtain ⟨rfl, hi⟩ := key_injective w v (hc.1 u) (hc.1 v) he
        have hdist := hc.2 u w (Ne.symm h.1) hi
        omega
      simp [Nat.testBit_or, Nat.testBit_two_pow, hn, ih]
    next => exact ih

structure Move where
  bit : Nat
  bans : Nat
  deriving Repr, DecidableEq

def move (p : Site) (i : Nat) : Move := ⟨key p i, blocked p i sites⟩

def palette (p : Site) : Nat := if Middle p then 8 else 9

def choices (p : Site) : List Move :=
  (List.range (palette p)).map fun n => move p (n+1)

def viable : List (List Move) → Nat → Bool
  | [], _ => true
  | opts :: rest, b =>
    opts.any fun op => !(b.testBit op.bit) && viable rest (b ||| op.bans)

def Fits (c : Site → Nat) (b : Nat) : Prop := ∀ v, b.testBit (key v (c v)) = false

def Missing (c : Site → Nat) : Prop := ∀ v, Middle v → c v ≠ 9

theorem counterexample_survives (c : Site → Nat) (hc : Packing stripDist c)
    (hm : Missing c) (xs : List Site) (b : Nat) (hb : Fits c b) :
    viable (xs.map choices) b = true := by
  induction xs generalizing b with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons, viable, List.any_eq_true]
    have hp := hc.1 v
    have hpal : c v ≤ palette v := by
      unfold palette
      split
      next h => have := hm v h; omega
      next => omega
    refine ⟨move v (c v), ?_, ?_⟩
    · unfold choices
      apply List.mem_map.mpr
      exact ⟨c v - 1, List.mem_range.mpr (by omega), by congr 1; omega⟩
    · have hnext : Fits c (b ||| (move v (c v)).bans) := by
        intro w
        simp [Nat.testBit_or, hb w, move, blocked_safe c hc]
      simpa [move, hb v] using ih _ hnext

/-- Fill the deficient middle first, then alternate between its two margins. -/
def columnOrder : List (Fin 20) :=
  [6,7,8,9,10,11,12,13,5,14,4,15,3,16,2,17,1,18,0,19]

def plan : List Site := columnOrder.flatMap fun j => (List.finRange 4).map fun r => (j,r)

def windowTest : Bool := viable (plan.map choices) 0

theorem no_missing_of_test (ht : windowTest = false) (c : Site → Nat)
    (hc : Packing stripDist c) : ¬Missing c := by
  intro h
  have f := counterexample_survives c hc h plan 0 (by intro v; simp)
  change windowTest = true at f
  simp [ht] at f

end FourRow.Search
