import Paper.AllNine

namespace FourRow.Paper

/-- Zero denotes an unprescribed vertex of the period-four template. -/
def lowTile (j r : Nat) := if (j+r)%2=1 then 1 else if j%2=0 then 2+(j/2+r/2)%2 else 0
def low (j r : Nat) := lowTile (j%4) (r%4)
def ExtendsF {q} (c : Vertex q→Nat) := ∀v, low v.1.val v.2.val≠0 → c v=low v.1.val v.2.val
def FixedNine (q : Nat) := {c : NineColors q // ExtendsF c.val}

def blockFits (a : Location) (i : Bix) : Prop := ∀ j : Fin 16, ∀ r : Fin 4,
  let d := low (j.val+a.1.val) (r.val+a.2.val)
  d≠0 → bLayout i j.val r=d
instance (a i) : Decidable (blockFits a i) := by unfold blockFits; infer_instance

private instance (P : Location→Prop) [DecidablePred P] : Decidable (∀a,P a) :=
  decidable_of_iff (∀t : Fin 8,∀r : Fin 4,P (t,r)) ⟨fun h a => h a.1 a.2,fun h t r => h (t,r)⟩

def finExistsDec {n : Nat} (P : Fin n→Prop) [DecidablePred P] : Decidable (∃i,P i) :=
  decidable_of_iff ((List.finRange n).any (fun i => decide (P i))=true) ⟨fun h => by
    obtain ⟨i,_,ok⟩ := List.any_eq_true.mp h; exact ⟨i,of_decide_eq_true ok⟩,fun ⟨i,h⟩ =>
      List.any_eq_true.mpr ⟨i,List.mem_ofFn.mpr ⟨i,rfl⟩,decide_eq_true h⟩⟩
attribute [local instance] finExistsDec

private theorem fits_group : ∀a : Location,∀i j : Bix,group i=group j → (blockFits a i ↔ blockFits a j) := by native_decide

def labelMap {s : Nat} (hs : 0<s) (p : Location×Parameters s) : NineColors (16*s) :=
  anchorMap (by omega) (p.1,originTile hs (paramRun p.2))

theorem labelMap_bij {s : Nat} (hs : 0<s) : Bijective (labelMap hs) := by
  constructor
  · rintro ⟨a,x⟩ ⟨b,y⟩ eq
    have e := (anchorMap_bij (q := 16*s) (by omega)).1 _ _ eq
    exact Prod.ext (congrArg (fun z : Location×OriginColors (16*s) _ => z.1) e) ((paramRun_bij hs).1 _ _ ((originTile_bij hs).1 _ _ (congrArg Prod.snd e)))
  · intro c; obtain ⟨⟨a,d⟩,h⟩ := (anchorMap_bij (by omega)).2 c
    obtain ⟨w,rfl⟩ := (originTile_bij hs).2 d; obtain ⟨p,rfl⟩ := (paramRun_bij hs).2 w
    exact ⟨(a,p),h⟩

private theorem low_move {s} (hs : 0<s) (a : Location) (v : Vertex (16*s)) :
    let z := move v (site (by omega : 10≤16*s) a)
    low z.1.val z.2.val = low (v.1.val+a.1.val) (v.2.val+a.2.val) := by
  change lowTile (((v.1.val+a.1.val)%(16*s))%4) (((v.2.val+a.2.val)%4)%4)=_
  rw [Nat.mod_mod_of_dvd _ (show 4∣16*s from ⟨4*s,by omega⟩),Nat.mod_mod]; rfl

private theorem template_iff {s} (hs : 0<s) (a : Location) (w : Coherent s) :
    ExtendsF (anchorMap (by omega) (a,originTile hs w)).val ↔
      blockFits a (w.val ⟨0,hs⟩) := by
  let zero : Fin s := ⟨0,hs⟩
  let A := site (by omega : 10≤16*s) a
  let d : Vertex (16*s)→Nat := (originTile hs w).val
  let c : Vertex (16*s)→Nat := fromOrigin (by omega) a d
  have eval (v : Vertex (16*s)) : c (move v A)=d v := congrArg d (move_cancel v A).1
  constructor
  · intro hf j r; dsimp only; intro nz
    let v : Vertex (16*s) := (⟨j.val,by have := j.isLt; omega⟩,r)
    have l := low_move hs a v
    have eq := hf (move v A) (by rwa [l])
    change c (move v A)=_ at eq; rw [eval,l] at eq
    have ix : tileIndex hs j.val=zero := Fin.ext (by change j.val/16%s=0; simp [Nat.div_eq_of_lt j.isLt])
    change bLayout (w.val (tileIndex hs j.val)) (j.val%16) r=_ at eq
    rwa [ix,Nat.mod_eq_of_lt j.isLt] at eq
  · intro hf u nz
    obtain ⟨v,hv⟩ := moved_onto A u false false; change move v A=u at hv; subst u
    have l := low_move hs a v
    change c (move v A)=_; rw [eval,l]; rw [l] at nz
    let j : Fin 16 := ⟨v.1.val%16,by omega⟩
    let ix := tileIndex hs v.1.val
    have good := (fits_group a _ _ (w.property zero ix)).mp hf
    have same : low (j.val+a.1.val) (v.2.val+a.2.val)=low (v.1.val+a.1.val) (v.2.val+a.2.val) := by
      unfold low; have e : (v.1.val%16+a.1.val)%4=(v.1.val+a.1.val)%4 := by omega
      exact congrArg (fun k => lowTile k _) e
    exact (good j v.2 (same.symm ▸ nz)).trans same

def representative {s : Nat} : Parameters s → Bix
  | .inl i => singletonIndex i
  | .inr (a,_) => mixedIndex a 0

theorem fixed_iff_tag {s : Nat} (hs : 0<s) (p : Location×Parameters s) :
    ExtendsF (labelMap hs p).val ↔ blockFits p.1 (representative p.2) := by
  rw [labelMap,template_iff]
  apply fits_group
  cases p with | mk a t => cases t with
    | inl i => rfl
    | inr t => exact (mixed_group _ _).trans (mixed_group _ _).symm

def tags (k : Nat) (rep : Fin k→Bix) := (List.finRange 8).flatMap fun t =>
  (List.finRange 4).flatMap fun r => ((List.finRange k).filter fun i => decide (blockFits (t,r) (rep i))).map fun i => ((t,r),i)

def soloTags := tags 16 singletonIndex
def mixTags := tags 4 (fun a => mixedIndex a 0)
private theorem soloLen : soloTags.length=64 := by native_decide
private theorem mixLen : mixTags.length=16 := by native_decide
def soloTag (i : Fin 64) := soloTags[i.val]'(soloLen.symm ▸ i.isLt)
def mixTag (i : Fin 16) := mixTags[i.val]'(mixLen.symm ▸ i.isLt)

private theorem soloCovers : ∀a : Location,∀k : Fin 16,blockFits a (singletonIndex k) ↔ ∃i : Fin 64,soloTag i=(a,k) := by native_decide
private theorem mixCovers : ∀a : Location,∀k : Fin 4,blockFits a (mixedIndex k 0) ↔ ∃i : Fin 16,mixTag i=(a,k) := by native_decide
private theorem soloUnique : ∀i j : Fin 64, soloTag i=soloTag j → i=j := by native_decide
private theorem mixUnique : ∀i j : Fin 16, mixTag i=mixTag j → i=j := by native_decide

def FixedParam (s : Nat) := Sum (Fin 64) (Fin 16×(Fin s→Fin 4))
def forgetFixed {s : Nat} : FixedParam s → Location×Parameters s
  | .inl i => ((soloTag i).1,.inl (soloTag i).2)
  | .inr (i,v) => ((mixTag i).1,.inr ((mixTag i).2,v))

theorem fixed_bijection {s : Nat} (hs : 0<s) : Equinumerous (FixedParam s) (FixedNine (16*s)) := by
  let f (x : FixedParam s) : FixedNine (16*s) := ⟨labelMap hs (forgetFixed x),(fixed_iff_tag hs _).mpr (by
    cases x with
    | inl i => exact (soloCovers _ _).mpr ⟨i,rfl⟩
    | inr x => exact (mixCovers _ _).mpr ⟨x.1,rfl⟩)⟩
  refine ⟨f,?_,?_⟩
  · intro x y e; have same := (labelMap_bij hs).1 _ _ (congrArg Subtype.val e)
    cases x with
    | inl i => cases y with
      | inl j => exact congrArg Sum.inl (soloUnique i j (Prod.ext (congrArg (fun z : Location×Parameters s => z.1) same) (Sum.inl.inj (congrArg Prod.snd same))))
      | inr y => cases congrArg Prod.snd same
    | inr x => cases y with
      | inl j => cases congrArg Prod.snd same
      | inr y =>
        have e := Sum.inr.inj (congrArg Prod.snd same)
        exact congrArg Sum.inr (Prod.ext (mixUnique _ _ (Prod.ext (congrArg (fun z : Location×Parameters s => z.1) same) (congrArg (fun z : Fin 4×(Fin s→Fin 4) => z.1) e))) (congrArg (fun z : Fin 4×(Fin s→Fin 4) => z.2) e))
  · intro c; obtain ⟨⟨a,p⟩,eq⟩ := (labelMap_bij hs).2 c.val
    have ok := (fixed_iff_tag hs (a,p)).mp (eq.symm ▸ c.property)
    cases p with
    | inl k => obtain ⟨i,hi⟩ := (soloCovers a k).mp ok
               refine ⟨.inl i,Subtype.ext ?_⟩; change labelMap hs ((soloTag i).1,.inl (soloTag i).2)=_; rwa [hi]
    | inr p => obtain ⟨k,v⟩ := p; obtain ⟨i,hi⟩ := (mixCovers a k).mp ok
               refine ⟨.inr (i,v),Subtype.ext ?_⟩; change labelMap hs ((mixTag i).1,.inr ((mixTag i).2,v))=_; rwa [hi]

theorem fixed_nine_count {s : Nat} (hs : 0<s) : HasCard (FixedNine (16*s)) (64+16*4^s) :=
  eqsize_trans (add_card 64 _) (eqsize_trans (eqsize_sum (eqsize_refl _) (eqsize_trans
    (mul_card 16 _ (by decide)) (eqsize_prod (eqsize_refl _) (vector_card s)))) (fixed_bijection hs))

theorem fixed_nine_empty {q : Nat} (hq : 10≤q) (hd : ¬16∣q) : HasCard (FixedNine q) 0 :=
  ⟨Fin.elim0,fun a _ _ => Fin.elim0 a,fun c => False.elim (hd ((nine_iff_sixteen_dvd hq).mp ⟨c.val.val,c.val.property⟩))⟩

end FourRow.Paper
