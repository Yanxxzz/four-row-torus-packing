import Paper.Fixed

namespace FourRow.Paper

abbrev LowPhase := Fin 4×Fin 2
def lowLabel (x : Nat) := if x≤3 then x else 0
def phaseValue (p : LowPhase) (j r : Nat) := low (j+p.1.val) (r+p.2.val)
def HasPhase {q} (c : Vertex q→Nat) (p : LowPhase) := ∀v,lowLabel (c v)=phaseValue p v.1.val v.2.val

attribute [local instance] finExistsDec
private theorem hasSignature : ∀t : Fin 8,∀b : Fin 4,∀i : Bix,∃l : Fin 4,∃a : Fin 2,
    ∀k : Bix,group k=group i → ∀j : Fin 16,∀r : Fin 4,
      lowLabel (bLayout k j.val r)=phaseValue (l,a) (j.val+t.val) (r.val+b.val) := by native_decide

private theorem distinctPhase : ∀l u : Fin 4,∀r t : Fin 2,
    (∀j k : Fin 4,phaseValue (l,r) j.val k.val=phaseValue (u,t) j.val k.val) → (l,r)=(u,t) := by native_decide

theorem exactly_eight_templates : HasCard LowPhase 8 := mul_card 4 2 (by decide)

theorem unique_template {s : Nat} (hs : 0<s) (c : NineColors (16*s)) :
    ∃p : LowPhase, HasPhase c.val p ∧ ∀b,HasPhase c.val b → b=p := by
  obtain ⟨⟨loc,pa⟩,e⟩ := (labelMap_bij hs).2 c; subst c
  let w := paramRun pa
  let z : Fin s := ⟨0,hs⟩
  obtain ⟨l,a,good⟩ := hasSignature loc.1 loc.2 (w.val z)
  let phase : LowPhase := (l,a)
  have hf : HasPhase (labelMap hs (loc,pa)).val phase := by
    intro u; let anchor := site (by omega : 10≤16*s) loc
    obtain ⟨v,ev⟩ := moved_onto anchor u false false; change move v anchor=u at ev; subst u
    have value : (labelMap hs (loc,pa)).val (move v anchor)=(originTile hs w).val v :=
      congrArg (originTile hs w).val (move_cancel v anchor).1
    rw [value]; let i := tileIndex hs v.1.val
    have test := good (w.val i) (w.property i z) ⟨v.1.val%16,by omega⟩ v.2
    apply test.trans
    change lowTile (((v.1.val%16+loc.1.val)+l.val)%4) (((v.2.val+loc.2.val)+a.val)%4)=
      lowTile ((((v.1.val+loc.1.val)%(16*s))+l.val)%4) ((((v.2.val+loc.2.val)%4)+a.val)%4)
    rw [←Nat.mod_add_mod ((v.1.val+loc.1.val)%(16*s)) 4 l.val,
      Nat.mod_mod_of_dvd _ (show 4∣16*s from ⟨4*s,by omega⟩),Nat.mod_add_mod,Nat.mod_add_mod]
    exact congrArg (fun k => lowTile k _) (by omega)
  refine ⟨phase,hf,?_⟩
  rintro ⟨b,d⟩ hb; apply distinctPhase
  intro j r; let v : Vertex (16*s) := (⟨j.val,by have := j.isLt; omega⟩,r)
  exact (hb v).symm.trans (hf v)

end FourRow.Paper
