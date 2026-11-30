import Paper.AllNine
import Recheck.Cylinder

namespace FourRow.Paper

private def sampleCylinder (c : CylinderVertex → Nat) (a : Int) (b : Fin 4) (v : Nat) : Nat :=
  c (a + (v/4 : Nat), turn ⟨v%4, by omega⟩ b)

private theorem sampled_packing (c : CylinderVertex → Nat) (hc : GraphPacking cylinderEdge c)
    (a : Int) (b : Fin 4) : OnSites linearDist (sampleCylinder c a b) (List.range 192) 1 9 := by
  have pack := cylinder_strip_packing (n := 48) c hc a
  constructor
  · intro v _; exact hc.1 _
  · apply List.pairwise_iff_getElem.mpr
    intro u v hu hv lt he
    simp only [List.length_range] at hu hv
    simp only [List.getElem_range] at he ⊢
    let r : Fin 4 := ⟨u%4,by omega⟩
    let s : Fin 4 := ⟨v%4,by omega⟩
    let x : Vertex 48 := (⟨u/4,by omega⟩,turn r b)
    let y : Vertex 48 := (⟨v/4,by omega⟩,turn s b)
    have different : x ≠ y := by
      intro same
      have cols : u/4=v/4 := congrArg (fun p : Vertex 48 => p.1.val) same
      have rows : turn r b=turn s b := congrArg Prod.snd same
      have identical := congrArg (fun t => turn t (unturn b)) rows
      change turn (turn r b) (unturn b)=turn (turn s b) (unturn b) at identical
      rw [(turn_cancel r b).1,(turn_cancel s b).1] at identical
      have rems : u%4=v%4 := congrArg Fin.val identical
      omega
    have dist := pack.2 x y different he
    change sampleCylinder c a b u < gap (u/4) (v/4) + cyclicGap 4 (turn r b).val (turn s b).val at dist
    rwa [circular_turn] at dist

private theorem blocks_ones : ∀ b : Bix, ∀ i : Fin 64,
    value b i.val=1 ↔ (i.val/4+i.val%4)%2=1 := by decide

/-- On the two-way infinite cylinder, label one is exactly one side of its bipartition. -/
theorem cylinder_checkerboard (c : CylinderVertex → Nat) (hc : GraphPacking cylinderEdge c) :
    ∃ e : Fin 2, ∀ (j : Int) (s : Fin 4), c (j,s)=1 ↔ (j+(s.val : Int))%2=e.val := by
  obtain ⟨t,b,marks⟩ := cylinder_nine_positions c hc
  let phase : Fin 2 := ⟨(t.val+b.val+1)%2,by omega⟩
  refine ⟨phase,?_⟩
  intro j s
  let n := (j-(t.val : Int))/16
  let a := (t.val : Int)+16*n-16
  let f := sampleCylinder c a b
  have pattern (v : Nat) (_ : v<192) : f v=9 ↔ Anchor.mark9 v := by
    change c (a+(v/4 : Nat),turn ⟨v%4,by omega⟩ b)=9 ↔ _
    rw [marks]
    change (∃ z : Int, a+(v/4 : Nat)=(t.val : Int)+8*z ∧
      (((v%4+b.val)%4 : Nat) : Int)=((b.val : Int)+2*z)%4) ↔ v/4%8=0 ∧ v%4=v/4/8%2*2
    dsimp only [a]
    constructor
    · rintro ⟨z,hcol,hrow⟩; constructor <;> omega
    · rintro ⟨hcol,hrow⟩
      exact ⟨2*n-2+(v/4/8 : Nat),by omega,by omega⟩
  obtain ⟨ix,hix⟩ := catalog_witness (Anchor.center_catalog (sampled_packing c hc a b) pattern)
  let k := ((j-(t.val : Int))%16).toNat
  let row := turn s (unturn b)
  let idx := 4*k+row.val
  have hk : k<16 := by dsimp [k]; omega
  have hr := row.isLt
  have hi : idx<64 := by dsimp [idx]; omega
  have entry : value ix idx=f (64+idx) := by
    unfold value; rw [hix]; simp [hi,List.getElem?_range hi,f]
  have phys : f (64+idx)=c (j,s) := by
    change c (a+((64+idx)/4 : Nat),turn ⟨(64+idx)%4,by omega⟩ b)=c (j,s)
    have col : a+((64+idx)/4 : Nat)=j := by dsimp [idx,k,a,n]; omega
    have rv : (⟨(64+idx)%4,by omega⟩ : Fin 4)=row := Fin.ext (by dsimp [idx]; omega)
    rw [col,rv,(turn_cancel s b).2]
  rw [← phys,← entry,blocks_ones ix ⟨idx,hi⟩]
  have rowEq := congrArg Fin.val (turn_cancel s b).2
  change (row.val+b.val)%4=s.val at rowEq
  change (idx/4+idx%4)%2=1 ↔ (j+(s.val : Int))%2=((t.val+b.val+1)%2 : Nat)
  rw [show idx/4=k by dsimp [idx]; omega,show idx%4=row.val by dsimp [idx]; omega]
  have colEq : (k : Int)+(t.val : Int)+16*n=j := by dsimp [k,n]; omega
  have rowSum : (row.val : Int)+(b.val : Int)=(s.val : Int)+4*((row.val+b.val)/4 : Nat) := by omega
  have bits (u : Nat) : u%2=0 ∨ u%2=1 := by omega
  rcases bits (k+row.val) with h|h <;> rcases bits (t.val+b.val) with p|p <;> omega

end FourRow.Paper
