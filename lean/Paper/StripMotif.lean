import Paper.SmallCount
import Paper.Fixed

namespace FourRow.Paper.StripMotif

/-- Zero denotes an unspecified entry of the seven-column matrix, in column-major order. -/
def matrix (a b : Fin 2) := let x := 4+a.val; let y := 6+b.val
  [x,0,y,1, 1,3,1,2, 9-x,1,13-y,1, 1,2,1,3, 8,1,x,1, 1,3,1,2, y,0,9-x,1]

def orient (d : Fin 4) (reflect reverse start : Fin 2) (j : Fin 7) (r : Fin 4) : Vertex 8 :=
  (⟨if reverse.val=0 then start.val+j.val else 7-(start.val+j.val),by
    have := j.isLt; have := start.isLt; split <;> omega⟩,
   ⟨(d.val+(if reflect.val=0 then r.val else 4-r.val))%4,by omega⟩)

def Appears (c : Vertex 8→Nat) :=
  ∃ a b : Fin 2, ∃ d : Fin 4, ∃ reflect reverse start : Fin 2, ∀ j : Fin 7, ∀ r : Fin 4,
    let x := (matrix a b)[4*j.val+r.val]?.getD 0
    x=0 ∨ c (orient d reflect reverse start j r)=x

attribute [local instance] finExistsDec
instance (c : Vertex 8→Nat) : Decidable (Appears c) := by unfold Appears; infer_instance

private def cell (v : Nat) : Vertex 8 := (⟨v/4%8,by omega⟩,⟨v%4,by omega⟩)
private def readWord (w : List Nat) (v : Vertex 8) := w[4*v.1.val+v.2.val]?.getD 0
private def initial := (List.range 32).foldl (fun m v => m ||| 2^(SmallCount.key v 9)) 0
private def candidates := SmallCount.words (SmallCount.plan 16 (List.range 32)) initial

set_option exponentiation.threshold 600 in
private theorem safe_low : ∀ u : Fin 32, ∀ i : Fin 8,
    initial.testBit (SmallCount.key u.val (i.val+1))=false := by decide

private theorem strip_geometry : ∀ u v : Fin 32,
    flatDist 16 u.val v.val=stripDist (cell u.val) (cell v.val) ∧
    (cell u.val=cell v.val → u=v) := by decide

private theorem every_word : candidates.all (fun w => decide (Appears (readWord w))) := by native_decide

/-- Every eight-color packing of the eight-column open strip contains one of the four
    seven-column motifs up to the stated row symmetries and column reversal. -/
theorem eight_column_motif (c : Vertex 8→Nat) (hc : GraphPackingK 8 (stripEdge 8) c) : Appears c := by
  let f (u : Nat) := c (cell u)
  let w := (List.range 32).map f
  have packing := (graphPacking_strip_iff c).mp (hc.mono (by decide : 8≤9))
  have member : w∈candidates := by
    apply SmallCount.assignment_mem (bounds := fun v hv => by have := List.mem_range.mp hv; omega)
    · intro u hu; have h := hc.1 (cell u); change 1≤f u ∧ f u≤8 at h
      have safe := safe_low ⟨u,List.mem_range.mp hu⟩ ⟨f u-1,by omega⟩
      exact ⟨h.1,by omega,by simpa [show f u-1+1=f u by omega] using safe⟩
    · apply List.pairwise_iff_getElem.mpr
      intro u v hu hv lt eq
      simp only [List.length_range] at hu hv
      simp only [List.getElem_range] at eq ⊢
      have geom := strip_geometry ⟨u,hu⟩ ⟨v,hv⟩
      rw [geom.1]
      apply packing.2 _ _ _ eq
      intro same
      have h : u=v := congrArg Fin.val (geom.2 same); omega
  have result := of_decide_eq_true (List.all_eq_true.mp every_word w member)
  have eq : readWord w=c := by
    funext v
    have bound : 4*v.1.val+v.2.val<32 := by have := v.1.isLt; have := v.2.isLt; omega
    have pos : cell (4*v.1.val+v.2.val)=v := by
      apply Prod.ext <;> apply Fin.ext
      · change (4*v.1.val+v.2.val)/4%8=v.1.val
        rw [show (4*v.1.val+v.2.val)/4=v.1.val by have := v.2.isLt; omega,Nat.mod_eq_of_lt v.1.isLt]
      · change (4*v.1.val+v.2.val)%4=v.2.val; have := v.2.isLt; omega
    simp [readWord,w,f,List.getElem?_range bound,pos]
  rwa [eq] at result

end FourRow.Paper.StripMotif
