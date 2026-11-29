import Paper.PairCheck

namespace FourRow.Paper.PairGraph

/-- Four successive letters, stored with the most recent one first. -/
def four (p : Nat→Letter) (j : Nat) : Word := [p (j+3),p (j+2),p (j+1),p j]

theorem four_next (p : Nat→Letter) (j : Nat) : appendLetter (p (j+4)) (four p j)=four p (j+1) := by
  simp [appendLetter,four,Nat.add_assoc]

theorem four_fits {p : Nat→Letter} (good : ∀i h,0<h → compatible (p i) (p (i+h)) h) (j : Nat) :
    fits (p (j+4)) 1 (four p j) := by
  simp only [four,fits,Bool.and_true,Bool.and_eq_true]
  exact ⟨by simpa [Nat.add_assoc] using good (j+3) 1 (by decide),
    by simpa [Nat.add_assoc] using good (j+2) 2 (by decide),
    by simpa [Nat.add_assoc] using good (j+1) 3 (by decide),good j 4 (by decide)⟩

theorem four_state {p : Nat→Letter} (good : ∀i h,0<h → compatible (p i) (p (i+h)) h) {j}
    (labels : ∀h,h<4 → p (j+h)∈ordinary) : four p j∈states := by
  have h0 := oneStep (w := []) (a := p j) (by simpa using labels 0 (by decide)) rfl
  have h1 := oneStep (w := [p j]) (labels 1 (by decide)) (by simpa [fits] using good j 1 (by decide))
  have h2 := oneStep (w := [p (j+1),p j]) (labels 2 (by decide)) (by
    simp only [fits,Bool.and_true,Bool.and_eq_true]; exact ⟨by simpa [Nat.add_assoc] using good (j+1) 1 (by decide),good j 2 (by decide)⟩)
  have h3 := oneStep (w := [p (j+2),p (j+1),p j]) (labels 3 (by decide)) (by
    simp only [fits,Bool.and_true,Bool.and_eq_true]; exact ⟨by simpa [Nat.add_assoc] using good (j+2) 1 (by decide),
      by simpa [Nat.add_assoc] using good (j+1) 2 (by decide),good j 3 (by decide)⟩)
  exact List.mem_flatMap.mpr ⟨_,h0,List.mem_flatMap.mpr ⟨_,h1,List.mem_flatMap.mpr ⟨_,h2,
    List.mem_flatMap.mpr ⟨_,h3,List.mem_singleton.mpr rfl⟩⟩⟩⟩

theorem four_path {p : Nat→Letter} (good : ∀i h,0<h → compatible (p i) (p (i+h)) h) (j t : Nat)
    (norms : ∀i,i<t → p (j+4+i)∈ordinary) : four p (j+t)∈ends t (four p j) := by
  induction t with
  | zero => simp [ends]
  | succ t ih =>
    have pre := ih (fun i hi => norms i (by omega))
    have last := oneStep (w := four p (j+t)) (a := p (j+t+4))
      (by simpa [Nat.add_right_comm] using norms t (by omega)) (four_fits good _)
    rw [four_next] at last
    have step : four p (j+t+1)∈ends 1 (four p (j+t)) := List.mem_flatMap.mpr ⟨_,last,by simp [ends]⟩
    exact append_path pre step

theorem four_bridge {p : Nat→Letter} (good : ∀i h,0<h → compatible (p i) (p (i+h)) h)
    (j : Nat) (hm : p (j+4)∈marked) : bridge (four p j) (four p (j+5)) := by
  apply List.any_eq_true.mpr; refine ⟨p (j+4),hm,?_⟩
  change bridgeWalk (four p j) [p (j+4),p (j+5),p (j+5+1),p (j+5+2),p (j+5+3)]=true
  have step (i : Nat) (xs : Word) : bridgeWalk (four p i) (p (i+4)::xs)=bridgeWalk (four p (i+1)) xs := by
    simp [bridgeWalk,four_fits good,four_next]
  rw [step]; change bridgeWalk (four p (j+1)) (p (j+1+4)::_)=true
  rw [step]; change bridgeWalk (four p (j+2)) (p (j+2+4)::_)=true
  rw [step]; change bridgeWalk (four p (j+3)) (p (j+3+4)::_)=true
  rw [step]; change bridgeWalk (four p (j+4)) (p (j+4+4)::_)=true
  rw [step]; rfl

theorem single_cycle {p : Nat→Letter} {n : Nat} (hn : 8≤n) (even : n%2=0)
    (good : ∀i h,0<h → compatible (p i) (p (i+h)) h) (period : ∀i,p (i+n)=p i)
    (mark : p 0∈marked) (normal : ∀i,0<i → i<n → p i∈ordinary) : 8∣n := by
  have f := four_state good (j := 1) (fun i hi => normal _ (by omega) (by omega))
  have path := four_path good 1 (n-5) (fun i hi => normal _ (by omega) (by omega))
  rw [show 1+(n-5)=n-4 by omega] at path
  have m := four_bridge good (n-4) (by rw [show n-4+4=0+n by omega,period]; exact mark)
  have e : four p (n-4+5)=four p 1 := by
    simp only [four]; rw [show n-4+5+3=4+n by omega,show n-4+5+2=3+n by omega,
      show n-4+5+1=2+n by omega,show n-4+5=1+n by omega,period,period,period,period]
  rw [e] at m
  have res := excludes_single f path m (by omega) (by omega)
  exact Nat.dvd_of_mod_eq_zero (by omega)

end FourRow.Paper.PairGraph
