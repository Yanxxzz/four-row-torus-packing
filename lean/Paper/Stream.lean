import Paper.Six

namespace FourRow.Paper

def sample (m : Nat → Nat) (j : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => m j :: sample m (j+1) n

theorem sample_append (m : Nat → Nat) (j n t : Nat) :
    sample m j (n+t) = sample m j n ++ sample m (j+n) t := by
  induction n generalizing j with
  | zero => simp [sample]
  | succ n ih => simp [Nat.succ_add,sample,ih,show j+1+n=j+(n+1) by omega]

@[simp] theorem length_sample (m : Nat → Nat) (j n : Nat) : (sample m j n).length=n := by
  induction n generalizing j <;> simp_all [sample]

theorem mem_sample {m : Nat → Nat} {j n v : Nat} :
    v ∈ sample m j n ↔ ∃ i, i<n ∧ m (j+i)=v := by
  induction n generalizing j with
  | zero => simp [sample]
  | succ n ih =>
    rw [sample,List.mem_cons,ih]
    constructor
    · rintro (rfl|⟨i,hi,he⟩)
      · exact ⟨0,by omega,by simp⟩
      · exact ⟨i+1,by omega,by rwa [show j+(i+1)=j+1+i by omega]⟩
    · rintro ⟨i,hi,he⟩; cases i with
      | zero => exact Or.inl (by simpa using he.symm)
      | succ i => exact Or.inr ⟨i,by omega,by rwa [show j+1+i=j+(i+1) by omega]⟩

theorem flat_at {q} (hq : 0<q) (c : Vertex q→Nat) (s j r : Nat) (hr : r<4) :
    flatWindow hq c s (4*j+r) = periodic hq c (s+j) ⟨r,hr⟩ := by
  simp [flatWindow,show (4*j+r)/4=j by omega,show (4*j+r)%4=r by omega]

def stream {q} (hq : 0<q) (c : Vertex q→Nat) (j : Nat) :=
  (maskAt (flatWindow hq c j) 0).val

theorem shift_mask {q} (hq : 0<q) (c : Vertex q→Nat) (j t : Nat) :
    (maskAt (flatWindow hq c j) t).val = stream hq c (j+t) := by
  have same (r : Nat) (hr : r<4) : flatWindow hq c j (4*t+r) =
      flatWindow hq c (j+t) (4*0+r) := by rw [flat_at _ _ _ _ _ hr,flat_at _ _ _ _ _ hr]; simp
  unfold stream maskAt
  have z : flatWindow hq c j (4*t) = flatWindow hq c (j+t) (4*0) := by simpa only [Nat.add_zero] using same 0 (by decide)
  rw [z,same 1 (by decide),same 2 (by decide),same 3 (by decide)]

theorem word_stream {q} (hq : 0<q) (c : Vertex q→Nat) (start j n : Nat) :
    word (flatWindow hq c start) j n = sample (stream hq c) (start+j) n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => simp [word,sample,shift_mask,ih,Nat.add_assoc]

theorem stream_bit {q} (hq : 0<q) (c : Vertex q→Nat) (j : Nat) (r : Fin 4) :
    (stream hq c j).testBit r.val = (periodic hq c j r == 1) := by
  unfold stream; rw [mask_bit _ _ _ r.isLt,flat_at]; rfl

theorem stream_period {q} (hq : 0<q) (c : Vertex q→Nat) (j : Nat) :
    stream hq c (j+q) = stream hq c j := by
  unfold stream maskAt flatWindow periodic
  congr 1 <;> simp [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.add_mod_left]

def rowPlus (r : Fin 4) (a : Nat) : Fin 4 := ⟨(r.val+a)%4,by omega⟩

def dominated3 (a b c : Nat) := ∀ r : Fin 4, a.testBit r.val ∨ b.testBit r.val ∨
    c.testBit r.val ∨ b.testBit (rowPlus r 1).val ∨ b.testBit (rowPlus r 3).val
instance (a b c : Nat) : Decidable (dominated3 a b c) := by unfold dominated3; infer_instance

private theorem nearRow : ∀ r s : Fin 4, rowDist r s ≤ 1 →
    s=r ∨ s=rowPlus r 1 ∨ s=rowPlus r 3 := by decide

private theorem same_of_zero {q a b : Nat} (ha : a<q) (hb : b<q) (hd : cyclicGap q a b=0) :
    a=b := by unfold cyclicGap gap at hd; omega

private theorem nearCol {q j b : Nat} (hq : 2<q) (hb : b<q)
    (hd : cyclicGap q ((j+1)%q) b≤1) : b=j%q ∨ b=(j+1)%q ∨ b=(j+2)%q := by
  let a := j%q
  have ha : a<q := Nat.mod_lt _ (by omega)
  have one : (j+1)%q=(a+1)%q := (Nat.mod_add_mod ..).symm
  have two : (j+2)%q=(a+2)%q := (Nat.mod_add_mod ..).symm
  rw [one] at hd; rw [one,two]
  change b=a ∨ _ 
  unfold cyclicGap gap at hd
  by_cases h2 : a+2<q
  · rw [Nat.mod_eq_of_lt (by omega : a+1<q)] at hd ⊢
    rw [Nat.mod_eq_of_lt h2]; omega
  · by_cases h1 : a+1<q
    · rw [Nat.mod_eq_of_lt h1] at hd ⊢
      rw [show a+2=q by omega,Nat.mod_self]; omega
    · rw [show a+1=q by omega,Nat.mod_self] at hd ⊢
      rw [show a+2=1+q by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : 1<q)]; omega

theorem stream_dominated {q : Nat} (hq : 2<q) {c : Vertex q→Nat} (dom : ∀ v, Dominated c v)
    (j : Nat) : let m := stream (by omega : 0<q) c
                dominated3 (m j) (m (j+1)) (m (j+2)) := by
  have pos : 0<q := by omega
  dsimp only
  intro r
  let atJ : Fin q := ⟨(j+1)%q,Nat.mod_lt _ pos⟩
  obtain ⟨⟨b,s⟩,one,dist⟩ := dom (atJ,r)
  change cyclicGap q ((j+1)%q) b.val + rowDist r s ≤ 1 at dist
  have hit (t : Nat) (r' : Fin 4) (col : b.val=t%q) (row : s=r') :
      (stream pos c t).testBit r'.val := by
    rw [stream_bit,beq_iff_eq]
    change c (⟨t%q,_⟩,r')=1
    exact (show (b,s)=(⟨t%q,Nat.mod_lt _ pos⟩,r') from Prod.ext (Fin.ext col) row) ▸ one
  by_cases same : b.val=(j+1)%q
  · rcases nearRow r s (by omega) with hr|hr|hr
    · exact Or.inr (Or.inl (hit _ _ same hr))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hit _ _ same hr))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (hit _ _ same hr))))
  · have nz : cyclicGap q ((j+1)%q) b.val ≠ 0 := fun h =>
      same (same_of_zero (Nat.mod_lt _ pos) b.isLt h).symm
    have hzero : rowDist r s=0 := by omega
    have hr : s=r := (Fin.ext (same_of_zero r.isLt s.isLt hzero)).symm
    rcases nearCol hq b.isLt (by omega : cyclicGap q ((j+1)%q) b.val ≤ 1) with a|a|a
    · exact Or.inl (hit _ _ a hr)
    · exact False.elim (same a)
    · exact Or.inr (Or.inr (Or.inl (hit _ _ a hr)))

end FourRow.Paper
