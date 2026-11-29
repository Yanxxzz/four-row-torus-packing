import Paper.Count
import Paper.Symmetry

namespace FourRow.Paper

def unturn {n} (t : Fin n) : Fin n :=
  ⟨(n-t.val)%n,Nat.mod_lt _ (by have := t.isLt; omega)⟩

theorem turn_cancel {n} (x t : Fin n) :
    turn (turn x t) (unturn t)=x ∧ turn (turn x (unturn t)) t=x := by
  have ht := t.isLt
  constructor <;> apply Fin.ext
  · change (((x.val+t.val)%n+(n-t.val)%n)%n)=x.val
    rw [Nat.mod_add_mod,Nat.add_mod_mod,show x.val+t.val+(n-t.val)=x.val+n by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt x.isLt]
  · change (((x.val+(n-t.val)%n)%n+t.val)%n)=x.val
    rw [Nat.mod_add_mod,Nat.add_right_comm,Nat.add_mod_mod,show x.val+t.val+(n-t.val)=x.val+n by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt x.isLt]

abbrev move {q} (v a : Vertex q) := moved v a false false
def negative {q} (a : Vertex q) : Vertex q := (unturn a.1,unturn a.2)

theorem move_cancel {q} (v a : Vertex q) :
    move (move v a) (negative a)=v ∧ move (move v (negative a)) a=v :=
  ⟨Prod.ext (turn_cancel _ _).1 (turn_cancel _ _).1,
   Prod.ext (turn_cancel _ _).2 (turn_cancel _ _).2⟩

abbrev Location := Fin 8×Fin 4
def site {q : Nat} (hq : 10≤q) (a : Location) : Vertex q :=
  (⟨a.1.val,by have := a.1.isLt; omega⟩,a.2)
def vertexZero {q : Nat} (hq : 0<q) : Vertex q := (⟨0,hq⟩,0)

theorem move_zero {q} (hq : 0<q) (a : Vertex q) : move (vertexZero hq) a=a := by
  apply Prod.ext <;> apply Fin.ext <;> simp [vertexZero,moved,axis,flip,turn,Nat.mod_eq_of_lt]

theorem location_unique {q} (hq : 10≤q) {c : Vertex q→Nat} (hc : GraphPackingK 9 (torusEdge q) c)
    {a b : Location} (ha : c (site hq a)=9) (hb : c (site hq b)=9) : a=b := by
  apply Classical.byContradiction; intro different
  have ne : site hq a≠site hq b := fun e => different (Prod.ext
    (Fin.ext (congrArg (fun v : Vertex q => v.1.val) e)) (congrArg (fun v : Vertex q => v.2) e))
  have bound := metricK hc _ _ ne (ha.trans hb.symm)
  rw [ha] at bound
  change 9<cyclicGap q a.1.val b.1.val+rowDist a.2 b.2 at bound
  have ar := a.1.isLt; have br := b.1.isLt; have rows : rowDist a.2 b.2≤2 := row_le_two a.2 b.2
  have cols : cyclicGap q a.1.val b.1.val≤7 := by unfold cyclicGap gap; omega
  omega

def atOrigin {q} (hq : 10≤q) (a : Location) (c : Vertex q→Nat) :=
  fun v => c (move v (site hq a))
def fromOrigin {q} (hq : 10≤q) (a : Location) (c : Vertex q→Nat) :=
  fun v => c (move v (negative (site hq a)))

def anchorMap {q} (hq : 10≤q) (p : Location×OriginColors q (by omega)) : NineColors q :=
  ⟨fromOrigin hq p.1 p.2.val,packed_image p.2.property.1 _ false false⟩

theorem anchorMap_bij {q} (hq : 10≤q) : Bijective (anchorMap hq) := by
  let pos : 0<q := by omega
  let f := anchorMap hq
  have atSite (p : Location×OriginColors q pos) : (f p).val (site hq p.1)=9 := by
    have e := (move_cancel (vertexZero pos) (site hq p.1)).1
    rw [move_zero] at e
    change p.2.val (move (site hq p.1) (negative (site hq p.1)))=9
    rw [e]; exact p.2.property.2
  refine ⟨?_,?_⟩
  · rintro ⟨a,c⟩ ⟨b,d⟩ eq
    change f (a,c)=f (b,d) at eq
    have hit := atSite (a,c); rw [eq] at hit
    have same := location_unique hq (f (b,d)).property hit (atSite (b,d))
    change a=b at same; subst b
    refine Prod.ext rfl ?_; apply Subtype.ext; funext v
    have e := congrArg (fun k : NineColors q => k.val (move v (site hq a))) eq
    change c.val (move (move v (site hq a)) (negative (site hq a)))=
      d.val (move (move v (site hq a)) (negative (site hq a))) at e
    rwa [(move_cancel _ _).1] at e
  · intro c
    obtain ⟨t,r,hit⟩ := origin_anchor hq c.property
    let a : Location := (t,r)
    have ha : c.val (site hq a)=9 := by
      simpa [periodic,site,a,Nat.mod_eq_of_lt (show t.val<q by have := t.isLt; omega)] using hit
    let d : OriginColors q pos := ⟨atOrigin hq a c.val,packed_image c.property _ false false,by
      change c.val (move (vertexZero pos) (site hq a))=9; rwa [move_zero]⟩
    refine ⟨(a,d),Subtype.ext (funext fun v => ?_)⟩
    exact congrArg c.val (move_cancel v (site hq a)).2

theorem anchor_decode {q} (hq : 10≤q) : Equinumerous (Location×OriginColors q (by omega)) (NineColors q) :=
  ⟨anchorMap hq,anchorMap_bij hq⟩

theorem labeled_nine_count {s : Nat} (hs : 0<s) :
    HasCard (NineColors (16*s)) (8*(64+16*4^s)) := by
  have h := eqsize_trans (mul_card 32 (16+4*4^s) (by decide)) (eqsize_trans
    (eqsize_prod (mul_card 8 4 (by decide)) (origin_count hs)) (anchor_decode (q := 16*s) (by omega)))
  rwa [show 8*(64+16*4^s)=32*(16+4*4^s) by omega]

theorem no_nine_count {q} (hq : 10≤q) (h : ¬16∣q) : HasCard (NineColors q) 0 :=
  ⟨Fin.elim0,fun a _ _ => Fin.elim0 a,fun c => False.elim (h ((nine_iff_sixteen_dvd hq).mp ⟨c.val,c.property⟩))⟩

end FourRow.Paper
