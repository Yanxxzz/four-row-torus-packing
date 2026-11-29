import Paper.Budget

namespace FourRow.Paper

def code (a b c d : Bool) : Fin 16 :=
  ⟨((if a then 1 else 0)+(if b then 2 else 0)+(if c then 4 else 0)+(if d then 8 else 0))%16,
    by omega⟩
def maskAt (c : Nat → Nat) (j : Nat) : Fin 16 :=
  code (c (4*j)==1) (c (4*j+1)==1) (c (4*j+2)==1) (c (4*j+3)==1)

private theorem readCode : ∀ a b c d : Bool, ∀ r : Fin 4,
    (code a b c d).val.testBit r.val = ([a,b,c,d][r.val]?.getD false) := by decide

theorem mask_bit (c : Nat → Nat) (j r : Nat) (hr : r<4) :
    (maskAt c j).val.testBit r = (c (4*j+r)==1) := by
  unfold maskAt; rw [readCode _ _ _ _ ⟨r,hr⟩]
  have v : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
  rcases v with h|h|h|h <;> subst r <;> rfl

def masks : List Nat := [0,1,2,4,8,5,10]
def allowed (m n : Nat) := ∀ r : Fin 4, ¬(m.testBit r.val ∧ n.testBit r.val)
instance (m n : Nat) : Decidable (allowed m n) := by unfold allowed; infer_instance

def shape (m : Nat) := ∀ r s : Fin 4, r.val < s.val → m.testBit r.val → m.testBit s.val →
  1 < rowDist r s
instance (m : Nat) : Decidable (shape m) := by unfold shape; infer_instance
theorem shape_masks : ∀ m : Fin 16, shape m.val → m.val ∈ masks := by decide

def holeRows (m : Nat) := (List.range 4).filter (fun r => !m.testBit r)
def holes (j : Nat) : List Nat → List Nat
  | [] => []
  | m::ms => ((holeRows m).map (4*j+·)) ++ holes (j+1) ms

def word (c : Nat → Nat) (j n : Nat) : List Nat :=
  match n with
  | 0 => []
  | t+1 => (maskAt c j).val :: word c (j+1) t

@[simp] theorem word_length (c : Nat → Nat) (j n : Nat) : (word c j n).length = n := by
  induction n generalizing j <;> simp_all [word]

theorem holes_word (c : Nat → Nat) (j n : Nat) : holes j (word c j n) =
    (List.range' (4*j) (4*n)).filter (fun v => !(c v == 1)) := by
  induction n generalizing j with
  | zero => simp [word,holes]
  | succ n ih =>
    simp only [word,holes,ih]
    rw [show 4*(n+1)=4+4*n by omega,← List.range'_append_1,List.filter_append,
        show 4*(j+1)=4*j+4 by omega]
    congr 1
    have he : holeRows (maskAt c j).val =
        (List.range 4).filter (fun r => !(c (4*j+r)==1)) := by
      apply List.filter_congr
      intro r hr; rw [mask_bit c j r (List.mem_range.mp hr)]
    have base : List.range' (4*j) 4 = (List.range 4).map (4*j+·) := by
      simp [List.range_eq_range',List.range'_succ]
    rw [he,base,List.filter_map]; rfl

def cost (ms : List Nat) := (ms.map fun m => (holeRows m).length).sum

theorem holes_length (j : Nat) (ms : List Nat) : (holes j ms).length = cost ms := by
  induction ms generalizing j with
  | nil => rfl
  | cons m ms ih => simp [holes,cost,ih]

def goodWord (prev : Nat) : List Nat → Prop
  | [] => True
  | m::ms => m ∈ masks ∧ allowed prev m ∧ goodWord m ms

private theorem cost2 : ∀ m : Fin 16, m.val ∈ masks → 2 ≤ (holeRows m.val).length := by decide

theorem good_cost {w : List Nat} {prev : Nat} (h : goodWord prev w) : 2*w.length ≤ cost w := by
  induction w generalizing prev with
  | nil => decide
  | cons m ms ih =>
    obtain ⟨hm,_,hr⟩ := h
    have hil : m<16 := by simp [masks] at hm; omega
    have h2 := cost2 ⟨m,hil⟩ hm
    change 2 ≤ (holeRows m).length at h2
    have rest := ih hr
    change 2*(ms.length+1) ≤ (holeRows m).length+cost ms; omega

/-- Every prefix is pruned only if its holes, together with the unavoidable
    two holes per future column, exceed the available total capacity. -/
def explore (limit : Nat) (f : List Nat → Bool) :
    Nat → Nat → Nat → List Nat → Bool
  | 0, _, used, rev => decide (used ≤ limit) && f rev.reverse
  | n+1, prev, used, rev => decide (used+2*(n+1) ≤ limit) &&
      masks.any (fun m => decide (allowed prev m) &&
        explore limit f n m (used+(holeRows m).length) (m::rev))

theorem explore_complete (limit : Nat) (f : List Nat → Bool) (w rev : List Nat) (prev used : Nat)
    (hg : goodWord prev w) (hb : used+cost w ≤ limit) (hf : f (rev.reverse++w)) :
    explore limit f w.length prev used rev := by
  induction w generalizing prev used rev with
  | nil => simpa [explore,cost] using And.intro hb hf
  | cons m ms ih =>
    have bound := good_cost hg
    obtain ⟨hm,ha,rest⟩ := hg
    simp only [List.length_cons,explore,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true]
    refine ⟨by simp only [List.length_cons] at bound; omega,m,hm,ha,?_⟩
    apply ih _ _ _ rest
    · change used+((holeRows m).length + cost ms) ≤ limit at hb
      omega
    · simpa using hf

end FourRow.Paper
