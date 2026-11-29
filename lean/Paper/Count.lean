import Paper.Catalog

namespace FourRow.Paper

theorem eqsize_trans {A B C : Type} (x : Equinumerous A B) (y : Equinumerous B C) :
    Equinumerous A C := by
  obtain ⟨f,inj,surj⟩ := x; obtain ⟨g,gi,gs⟩ := y
  refine ⟨g ∘ f,fun a b h => inj a b (gi _ _ h),?_⟩
  intro w; obtain ⟨v,rfl⟩ := gs w; obtain ⟨a,rfl⟩ := surj v; exact ⟨a,rfl⟩

theorem eqsize_refl (A : Type) : Equinumerous A A :=
  ⟨id,fun _ _ h => h,fun a => ⟨a,rfl⟩⟩

theorem eqsize_prod {A B C D : Type} (a : Equinumerous A C) (b : Equinumerous B D) :
    Equinumerous (A×B) (C×D) := by
  obtain ⟨f,fi,fs⟩ := a; obtain ⟨g,gi,gs⟩ := b
  refine ⟨fun p => (f p.1,g p.2),fun x y h => Prod.ext (fi _ _ (congrArg Prod.fst h))
    (gi _ _ (congrArg Prod.snd h)),?_⟩
  rintro ⟨c,d⟩; obtain ⟨x,rfl⟩ := fs c; obtain ⟨y,rfl⟩ := gs d; exact ⟨(x,y),rfl⟩

theorem eqsize_sum {A B C D : Type} (a : Equinumerous A C) (b : Equinumerous B D) :
    Equinumerous (Sum A B) (Sum C D) := by
  obtain ⟨f,fi,fs⟩ := a; obtain ⟨g,gi,gs⟩ := b
  refine ⟨Sum.map f g,?_,?_⟩
  · intro x y eq; cases x <;> cases y <;> simp_all [Sum.map] <;> first | exact fi _ _ eq | exact gi _ _ eq
  · intro z; cases z with
    | inl c => obtain ⟨x,rfl⟩ := fs c; exact ⟨.inl x,rfl⟩
    | inr d => obtain ⟨y,rfl⟩ := gs d; exact ⟨.inr y,rfl⟩

theorem add_card (a b : Nat) : HasCard (Sum (Fin a) (Fin b)) (a+b) := by
  let f (i : Fin (a+b)) : Sum (Fin a) (Fin b) := if h : i.val<a then .inl ⟨i.val,h⟩
    else .inr ⟨i.val-a,by have := i.isLt; omega⟩
  let g : Sum (Fin a) (Fin b) → Fin (a+b)
    | .inl i => ⟨i.val,by have := i.isLt; omega⟩
    | .inr j => ⟨a+j.val,by have := j.isLt; omega⟩
  have gf (i : Fin (a+b)) : g (f i)=i := by
    unfold f; split <;> apply Fin.ext <;> dsimp [g] <;> omega
  have fg (x) : f (g x)=x := by
    cases x with
    | inl i => simp [f,g,i.isLt]
    | inr j => simp [f,g,show ¬a+j.val<a by omega]; apply Fin.ext; exact Nat.add_sub_cancel_left a j.val
  exact ⟨f,fun i j e => (gf i).symm.trans ((congrArg g e).trans (gf j)),fun x => ⟨g x,fg x⟩⟩

theorem mul_card (a b : Nat) (ha : 0<a) : HasCard (Fin a×Fin b) (a*b) := by
  let f (i : Fin (a*b)) : Fin a×Fin b :=
    (⟨i.val%a,Nat.mod_lt _ ha⟩,⟨i.val/a,(Nat.div_lt_iff_lt_mul ha).mpr (by simpa [Nat.mul_comm] using i.isLt)⟩)
  let g (p : Fin a×Fin b) : Fin (a*b) := ⟨p.1.val+a*p.2.val,by
    have h := Nat.mul_le_mul_left a (show p.2.val+1≤b from p.2.isLt)
    rw [Nat.mul_succ] at h; have lo := p.1.isLt; omega⟩
  have gf (i) : g (f i)=i := Fin.ext (Nat.mod_add_div ..)
  have fg (p) : f (g p)=p := by
    apply Prod.ext
    · apply Fin.ext; change (p.1.val+a*p.2.val)%a=p.1.val
      simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt p.1.isLt]
    · apply Fin.ext; change (p.1.val+a*p.2.val)/a=p.2.val
      simp [Nat.add_mul_div_left _ _ ha,Nat.div_eq_of_lt p.1.isLt]
  exact ⟨f,fun i j e => (gf i).symm.trans ((congrArg g e).trans (gf j)),fun x => ⟨g x,fg x⟩⟩

theorem vector_card (s : Nat) : HasCard (Fin s→Fin 4) (4^s) := by
  induction s with
  | zero =>
    refine ⟨fun _ i => Fin.elim0 i,fun a b _ => Fin.ext (by have := a.isLt; have := b.isLt; simp at * <;> omega),
      fun f => ⟨0,funext fun i => Fin.elim0 i⟩⟩
  | succ s ih =>
    have headTail : Equinumerous (Fin 4×(Fin s→Fin 4)) (Fin (s+1)→Fin 4) := by
      let f (p : Fin 4×(Fin s→Fin 4)) : Fin (s+1)→Fin 4 := Fin.cases p.1 p.2
      refine ⟨f,fun a b eq => Prod.ext (congrFun eq 0) (funext fun i => congrFun eq i.succ),?_⟩
      intro w; exact ⟨(w 0,fun i => w i.succ),funext fun i => Fin.cases rfl (fun _ => rfl) i⟩
    have conn := eqsize_trans (mul_card 4 (4^s) (by decide))
      (eqsize_trans (eqsize_prod (eqsize_refl _) ih) headTail)
    simpa [HasCard,Nat.pow_succ,Nat.mul_comm] using conn

def Parameters (s : Nat) := Sum (Fin 16) (Fin 4×(Fin s→Fin 4))

def singletonIndex (i : Fin 16) : Bix := ⟨i.val,by have := i.isLt; omega⟩
def mixedIndex (a b : Fin 4) : Bix := ⟨16+4*a.val+b.val,by have := a.isLt; have := b.isLt; omega⟩

theorem mixed_group (a b : Fin 4) : group (mixedIndex a b)=16+a.val := by
  have ha := a.isLt; have hb := b.isLt
  change (if 16+4*a.val+b.val<16 then 16+4*a.val+b.val else 16+(16+4*a.val+b.val-16)/4)=16+a.val
  split <;> omega

def paramRun {s : Nat} : Parameters s → Coherent s
  | .inl i => ⟨fun _ => singletonIndex i,fun _ _ => rfl⟩
  | .inr (a,v) => ⟨fun j => mixedIndex a (v j),fun _ _ => (mixed_group _ _).trans (mixed_group _ _).symm⟩

theorem paramRun_bij {s : Nat} (hs : 0<s) : Bijective (@paramRun s) := by
  let decode := @paramRun s
  let z : Fin s := ⟨0,hs⟩
  refine ⟨?_,?_⟩
  · intro p t eq
    have cell (i : Fin s) : ((decode p).val i).val=((decode t).val i).val :=
      congrArg (fun w : Coherent s => (w.val i).val) eq
    cases p with
    | inl i =>
      cases t with
      | inl j => exact congrArg Sum.inl (Fin.ext (cell z))
      | inr t => obtain ⟨a,v⟩ := t; have e := cell z; change i.val=16+4*a.val+(v z).val at e
                 have := i.isLt; omega
    | inr p =>
      obtain ⟨a,u⟩ := p; cases t with
      | inl j => have e := cell z; change 16+4*a.val+(u z).val=j.val at e
                 have := j.isLt; omega
      | inr t =>
        obtain ⟨b,v⟩ := t; apply congrArg Sum.inr; apply Prod.ext
        · have e := cell z; change 16+4*a.val+(u z).val=16+4*b.val+(v z).val at e
          have := (u z).isLt; have := (v z).isLt; apply Fin.ext; change a.val=b.val; omega
        · funext j; apply Fin.ext
          have e := cell j; change 16+4*a.val+(u j).val=16+4*b.val+(v j).val at e
          have := (u j).isLt; have := (v j).isLt; change (u j).val=(v j).val; omega
  · intro w; let k := w.val z
    by_cases low : k.val<16
    · refine ⟨.inl ⟨k.val,low⟩,Subtype.ext (funext fun j => Fin.ext ?_)⟩
      have e := w.property j z
      change group (w.val j)=group k at e
      change k.val=(w.val j).val
      simp only [group,if_pos low] at e; split at e <;> omega
    · let a : Fin 4 := ⟨(k.val-16)/4,by have := k.isLt; omega⟩
      let v (j : Fin s) : Fin 4 := ⟨((w.val j).val-16)%4,by omega⟩
      refine ⟨.inr (a,v),Subtype.ext (funext fun j => Fin.ext ?_)⟩
      have e := w.property j z
      change group (w.val j)=group k at e
      simp only [group,if_neg low] at e
      change 16+4*((k.val-16)/4)+(((w.val j).val-16)%4)=(w.val j).val
      split at e <;> omega

theorem parameter_runs {s : Nat} (hs : 0<s) : Equinumerous (Parameters s) (Coherent s) :=
  ⟨paramRun,paramRun_bij hs⟩

theorem origin_count {s : Nat} (hs : 0<s) :
    HasCard (OriginColors (16*s) (by omega)) (16+4*4^s) := by
  have mixed := eqsize_trans (mul_card 4 (4^s) (by decide)) (eqsize_prod (eqsize_refl _) (vector_card s))
  exact eqsize_trans (add_card 16 _) (eqsize_trans (eqsize_sum (eqsize_refl _) mixed)
    (eqsize_trans (parameter_runs hs) (origin_bijection hs)))

end FourRow.Paper
