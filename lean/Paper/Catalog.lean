import Paper.BlockGraph
import Paper.Placement

namespace FourRow.Paper

def Bijective {A B : Type} (f : A→B) : Prop :=
  (∀ a b, f a=f b → a=b) ∧ ∀b, ∃a,f a=b

def Equinumerous (A B : Type) := ∃ f : A→B, Bijective f
def HasCard (A : Type) (n : Nat) := Equinumerous (Fin n) A

def NineColors (q : Nat) := {c : Vertex q→Nat // GraphPackingK 9 (torusEdge q) c}
def OriginColors (q : Nat) (hq : 0<q) :=
  {c : Vertex q→Nat // GraphPackingK 9 (torusEdge q) c ∧ periodic hq c 0 0=9}
def Coherent (s : Nat) := {w : Fin s→Bix // ∀i j,group (w i)=group (w j)}

theorem catalog_witness {w : List Nat} (h : w∈blocks9.toList) : ∃i : Bix, block i=w := by
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp h
  have n : blocks9.toList.length=32 := by decide
  let ix : Bix := ⟨i,by omega⟩
  refine ⟨ix,?_⟩
  change (blocks9[i]?.getD [])=w
  rw [Array.getElem?_eq_getElem (by simpa using hi)]
  exact eq

theorem read_catalog {q} (hq : 0<q) {c : Vertex q→Nat} {t : Nat} {i : Bix}
    (h : block i=(List.range 64).map (flatWindow hq c (16*t))) {u : Nat} (hu : u<64) :
    value i u=flatWindow hq c (16*t) u := by
  unfold value; rw [h]; simp [hu,List.getElem?_range hu]

private theorem window_shift {q} (hq : 0<q) (c : Vertex q→Nat) (j v : Nat) :
    flatWindow hq c (16*j) (64+v) = flatWindow hq c (16*(j+1)) v := by
  simp [flatWindow,show 16*j+(64+v)/4=16*(j+1)+v/4 by omega,show (64+v)%4=v%4 by omega]

theorem extract_blocks {s : Nat} (hs : 0<s) (c : OriginColors (16*s) (by omega)) :
    ∃w : Coherent s, (@ringColor (tiled hs w.val) (16*s))=c.val := by
  let pos : 0<16*s := by omega
  have member (t) := catalog_witness (normalized_block hs c.property.1 c.property.2 t)
  let idx (t : Nat) : Bix := Classical.choose (member t)
  have cell (t u : Nat) (hu : u<64) : value (idx t) u=flatWindow pos c.val (16*t) u :=
    read_catalog pos (Classical.choose_spec (member t)) hu
  have connected (t : Nat) : After (idx t) (idx (t+1)) := by
    intro u v eq
    rw [cell _ _ u.isLt,cell _ _ v.isLt,←window_shift] at eq
    have hu := u.isLt; have hv := v.isLt
    have sep := ordered_sites (window_sites (by omega : 9<16*s) c.property.1 (16*t) 32)
      (u := u.val) (v := 64+v.val) (by omega) (by omega) eq
    rw [cell _ _ hu]
    simpa [linearDist,show (64+v.val)%4=v.val%4 by omega,
      show gap (u.val/4) ((64+v.val)/4)=16+v.val/4-u.val/4 by unfold gap; omega] using sep
  have common (t : Nat) : group (idx t)=group (idx 0) := by
    induction t with
    | zero => rfl
    | succ t ih => exact ((group_iff_adjacent _ _).mp (connected t)).symm.trans ih
  let cols : Coherent s := ⟨fun t => idx t.val,fun i j => (common _).trans (common _).symm⟩
  refine ⟨cols,?_⟩
  funext v
  obtain ⟨j,r⟩ := v
  have hj := j.isLt; have hr := r.isLt
  let u := 4*(j.val%16)+r.val
  have ue : u<64 := by dsimp [u]; omega
  change value (idx (j.val/16%s)) u = c.val (j,r)
  rw [Nat.mod_eq_of_lt (by omega : j.val/16<s),cell _ _ ue]
  have ep : 16*(j.val/16)+u/4=j.val := by dsimp [u]; omega
  simp [flatWindow,periodic,ep,show u%4=r.val by dsimp [u]; omega,Nat.mod_eq_of_lt hj]

theorem tile_read {s : Nat} (hs : 0<s) (w : Fin s→Bix) (j : Fin s) (u : Fin 64) :
    flatWindow (by omega : 0<16*s) (@ringColor (tiled hs w) (16*s)) (16*j.val) u.val =
      value (w j) u.val := by
  have hj := j.isLt; have hu := u.isLt
  let col := 16*j.val+u.val/4
  have hcol : col<16*s := by dsimp [col]; omega
  have ix : tileIndex hs col=j := Fin.ext (by
    change col/16%s=j.val
    rw [show col/16=j.val by dsimp [col]; omega,Nat.mod_eq_of_lt hj])
  have p : 4*(col%16)+u.val%4=u.val := by dsimp [col]; omega
  change bLayout (w (tileIndex hs (col%(16*s)))) ((col%(16*s))%16) ⟨u.val%4,by omega⟩=_
  rw [Nat.mod_eq_of_lt hcol,ix]; unfold bLayout; exact congrArg (value (w j)) p

theorem tile_injective {s : Nat} (hs : 0<s) {v w : Fin s→Bix}
    (eq : (@ringColor (tiled hs v) (16*s))=(@ringColor (tiled hs w) (16*s))) : v=w := by
  funext j
  apply catalog_distinct
  apply List.ext_getElem (by rw [catalog_lengths,catalog_lengths])
  intro k hk hk'
  have ku : k<64 := by rwa [catalog_lengths] at hk
  have e := congrArg (fun a => flatWindow (by omega : 0<16*s) a (16*j.val) k) eq
  have a := tile_read hs v j ⟨k,ku⟩
  have b := tile_read hs w j ⟨k,ku⟩
  have values := a.symm.trans (e.trans b)
  simpa [value,List.getElem?_eq_getElem hk,List.getElem?_eq_getElem hk'] using values

def originTile {s : Nat} (hs : 0<s) (w : Coherent s) : OriginColors (16*s) (by omega) :=
  ⟨@ringColor (tiled hs w.val) (16*s),tile_valid hs _ w.property,
    (show ∀i : Bix,value i 0=9 by decide) _⟩

theorem originTile_bij {s : Nat} (hs : 0<s) : Bijective (originTile hs) := by
  refine ⟨fun u v e => Subtype.ext (tile_injective hs (congrArg Subtype.val e)),?_⟩
  intro c; obtain ⟨w,e⟩ := extract_blocks hs c
  exact ⟨w,Subtype.ext e⟩

theorem origin_bijection {s : Nat} (hs : 0<s) : Equinumerous (Coherent s) (OriginColors (16*s) (by omega)) :=
  ⟨originTile hs,originTile_bij hs⟩

end FourRow.Paper
