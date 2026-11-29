import Paper.Upper
import Paper.NineData

namespace FourRow.Paper

abbrev Bix := Fin 32
def block (i : Bix) := blocks9[i.val]?.getD []
def value (i : Bix) (v : Nat) := (block i)[v]?.getD 0
def bLayout (i : Bix) : Layout := fun j r => value i (4*j+r.val)

/-- The first sixteen catalog entries are singleton components. The remaining
    sixteen entries form four complete components of order four. -/
def group (i : Bix) := if i.val<16 then i.val else 16+(i.val-16)/4

def After (i j : Bix) := ∀ u v : Fin 64, value i u.val = value j v.val →
  value i u.val < (16+v.val/4-u.val/4) + cyclicGap 4 (u.val%4) (v.val%4)
instance (i j : Bix) : Decidable (After i j) := by unfold After; infer_instance

theorem group_iff_adjacent : ∀ i j : Bix, After i j ↔ group i=group j := by native_decide
theorem catalog16 : ∀i, Checked 16 9 (bLayout i) := by native_decide
theorem catalog32 : ∀ i j : Bix, group i=group j →
    Checked 32 9 (join 16 (bLayout i) (bLayout j)) := by native_decide
theorem catalog_distinct : ∀ i j : Bix, block i=block j → i=j := by native_decide
theorem catalog_lengths : ∀i : Bix,(block i).length=64 := by decide

def tileIndex {s : Nat} (hs : 0<s) (j : Nat) : Fin s := ⟨j/16%s,Nat.mod_lt _ hs⟩
def tiled {s : Nat} (hs : 0<s) (w : Fin s→Bix) : Layout :=
  fun j r => bLayout (w (tileIndex hs j)) (j%16) r

/-- Arbitrary blocks from one component can be concatenated on a labeled cycle. -/
theorem tile_valid {s : Nat} (hs : 0<s) (w : Fin s→Bix)
    (same : ∀i j, group (w i)=group (w j)) : Valid (16*s) 9 (tiled hs w) := by
  apply ring_of_forward
  · intro j hj r
    let i : Fin s := ⟨j/16%s,Nat.mod_lt _ hs⟩
    exact (catalog16 (w i)).1 ⟨j%16,by omega⟩ r
  · intro j h hj hq hh r t hd he
    let i : Fin s := ⟨j/16%s,Nat.mod_lt _ hs⟩
    let k : Fin s := ⟨(j/16+1)%s,Nat.mod_lt _ hs⟩
    let col := j%16
    have jc : col<16 := Nat.mod_lt _ (by decide)
    have start : tiled hs w j r=bLayout (w i) col r := rfl
    have qpos : 0<16*s := by omega
    have endmod : ((j+h)%(16*s))%16=(col+h)%16 := by
      rw [Nat.mod_mod_of_dvd _ (show 16∣16*s from ⟨s,rfl⟩)]
      exact (Nat.mod_add_mod ..).symm
    by_cases small : col+h<16
    · have nowrap : j+h<16*s := by dsimp [col] at small; omega
      have target : tiled hs w ((j+h)%(16*s)) t = bLayout (w i) ((col+h)%16) t := by
        have dv : (j+h)/16=j/16 := by dsimp [col] at small; omega
        have idx : tileIndex hs ((j+h)%(16*s))=i := Fin.ext (by
          change ((j+h)%(16*s))/16%s=j/16%s; rw [Nat.mod_eq_of_lt nowrap,dv])
        unfold tiled; rw [idx,endmod]
      rw [start,target] at he
      exact ring_forward (checked_valid (catalog16 (w i))) jc (by omega) r t hd he
    · have rep : ((j+h)%(16*s))/16%s=(j/16+1)%s := by
        have dv : (j+h)/16=j/16+1 := by dsimp [col] at small; omega
        by_cases nz : j+h<16*s
        · rw [Nat.mod_eq_of_lt nz,dv]
        · have top : j/16+1=s := by omega
          have short : j+h-16*s<16 := by omega
          rw [Nat.mod_eq_sub_mod (by omega : 16*s≤j+h),Nat.mod_eq_of_lt (by omega : j+h-16*s<16*s),
            Nat.div_eq_of_lt short,top,Nat.mod_self,Nat.zero_mod]
      have target : tiled hs w ((j+h)%(16*s)) t = bLayout (w k) (col+h-16) t := by
        have idx : tileIndex hs ((j+h)%(16*s))=k := Fin.ext rep
        have em : (col+h)%16=col+h-16 := by rw [Nat.mod_eq_sub_mod (by omega : 16≤col+h),Nat.mod_eq_of_lt (by omega : col+h-16<16)]
        unfold tiled; rw [idx,endmod,em]
      have piece := checked_valid (catalog32 (w i) (w k) (same i k))
      have first : join 16 (bLayout (w i)) (bLayout (w k)) col r=tiled hs w j r := by
        simp [join,jc,start]
      have last : join 16 (bLayout (w i)) (bLayout (w k)) ((col+h)%32) t =
          tiled hs w ((j+h)%(16*s)) t := by
        rw [Nat.mod_eq_of_lt (by omega : col+h<32),target]; simp [join,small]
      have e := ring_forward piece (by omega : col<32) (by omega : h<32) r t hd
        (first.trans (he.trans last.symm))
      rwa [first] at e

end FourRow.Paper
