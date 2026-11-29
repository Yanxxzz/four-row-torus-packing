import Paper.Local

namespace FourRow.Paper

def join (b : Nat) (B P : Layout) : Layout :=
  fun j => if j < b then B j else P (j-b)

def padded (b p : Nat) (B P : Layout) : Layout :=
  fun j => if j < b then B j else P ((j-b)%p)

private theorem double_access {p z : Nat} (hz : z < p+p) (P : Layout) (r : Fin 4) :
    join p P P z r = P (z%p) r := by
  unfold join
  by_cases h : z < p
  · simp [h, Nat.mod_eq_of_lt h]
  · rw [if_neg h, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- Lemma 2.1. The blocks B, P, BP and PP control all positive numbers of
    repetitions, including the boundary case where a block has width k. -/
theorem seam {b p k : Nat} (B P : Layout) (hb : 0 < b) (hp : 0 < p)
    (kb : k ≤ b) (kp : k ≤ p) (bOK : Valid b k B) (pOK : Valid p k P)
    (bpOK : Valid (b+p) k (join b B P)) (ppOK : Valid (p+p) k (join p P P)) (t : Nat) :
    Valid (b+t*p) k (padded b p B P) := by
  cases t with
  | zero =>
    simp only [Nat.zero_mul, Nat.add_zero]
    have he : @ringColor (padded b p B P) b = @ringColor B b := by
      funext v; simp [ringColor, padded, v.1.isLt]
    change GraphPackingK k (torusEdge b) (ringColor (padded b p B P))
    rwa [he]
  | succ t =>
    let q := b+(t+1)*p
    have hq : q = b+t*p+p := by simp [q, Nat.succ_mul, Nat.add_assoc]
    change Valid q k _
    apply ring_of_forward
    · intro j _ r
      by_cases h : j < b
      · simpa only [padded, if_pos h] using bOK.1 (⟨j,h⟩,r)
      · simpa only [padded, if_neg h] using pOK.1 (⟨(j-b)%p, Nat.mod_lt _ hp⟩,r)
    · intro j h hj _ hk r s hd he
      by_cases nowrap : j+h < q
      · rw [Nat.mod_eq_of_lt nowrap] at he
        by_cases first : j < b
        · have last : j+h < b+p := by omega
          have agree (z : Nat) (hz : z < b+p) (u : Fin 4) :
              padded b p B P z u = join b B P z u := by
            by_cases hz' : z < b
            · simp [padded,join,hz']
            · simp [padded,join,hz',Nat.mod_eq_of_lt (by omega : z-b < p)]
          rw [agree _ (by omega) _,agree _ last _] at he
          rw [agree _ (by omega) _]
          exact ring_forward bpOK (by omega) (by omega) r s hd ((Nat.mod_eq_of_lt last).symm ▸ he)
        · let x := (j-b)%p
          have hx : x < p := Nat.mod_lt _ hp
          have hy : x+h < p+p := by omega
          have hsum : (x+h)%p = (j+h-b)%p := by
            dsimp [x]; rw [Nat.mod_add_mod, show j-b+h=j+h-b by omega]
          have aa : padded b p B P j r = join p P P x r := by
            simp [padded,first,join,hx,x]
          have bb : padded b p B P (j+h) s = join p P P (x+h) s := by
            rw [double_access hy,hsum]; simp [padded,show ¬j+h<b by omega]
          rw [aa,bb] at he
          rw [aa]
          exact ring_forward ppOK (by omega) (by omega) r s hd ((Nat.mod_eq_of_lt hy).symm ▸ he)
      · let z := j-(b+t*p)
        have hz : z < p := by dsimp [z]; omega
        have hj' : b+t*p ≤ j := by omega
        have hm : (j-b)%p = z := by
          rw [show j-b=z+t*p by dsimp [z]; omega, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hz]
        let y := j+h-q
        have hy : y < b := by dsimp [y]; omega
        have hwrap : (j+h)%q = y := by
          rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
        have hwrap' : (b+z+h)%(b+p) = y := by
          rw [Nat.mod_eq_sub_mod (by dsimp [z]; omega),Nat.mod_eq_of_lt (by dsimp [z]; omega)]
          dsimp [z,y]; omega
        have aa : padded b p B P j r = join b B P (b+z) r := by
          simp [padded,join,show ¬j<b by omega,show ¬b+z<b by omega,hm,
                show b+z-b=z by omega]
        have bb : padded b p B P ((j+h)%q) s = join b B P ((b+z+h)%(b+p)) s := by
          rw [hwrap,hwrap']; simp [padded,join,hy]
        rw [aa,bb] at he
        rw [aa]
        exact ring_forward bpOK (by omega) (by omega) r s hd he

end FourRow.Paper
