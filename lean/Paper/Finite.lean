import Paper.Columns
import Paper.Even

namespace FourRow.Paper

theorem ordered_sites {d : Distance} {c : Nat → Nat} {N lo hi : Nat}
    (h : OnSites d c (List.range N) lo hi) {u v : Nat} (huv : u<v) (hv : v<N)
    (he : c u=c v) : c u < d u v := by
  have hp := List.pairwise_iff_getElem.mp h.pairs u v (by simp; omega) (by simpa) huv
  simpa using hp (by simpa using he)

private theorem torus_masks {q k : Nat} {c : Nat → Nat}
    (h : OnSites (flatDist q) c (List.range (4*q)) 1 k) :
    (∀ j, j<q → (maskAt c j).val ∈ masks) ∧
    (∀ j, j+1<q → allowed (maskAt c j).val (maskAt c (j+1)).val) ∧
    (1<q → allowed (maskAt c (q-1)).val (maskAt c 0).val) := by
  constructor
  · intro j hj
    apply shape_masks
    intro r s hrs hr hs
    rw [mask_bit _ _ _ r.isLt] at hr
    rw [mask_bit _ _ _ s.isLt] at hs
    have er := beq_iff_eq.mp hr
    have es := beq_iff_eq.mp hs
    have rs := r.isLt
    have ss := s.isLt
    have b := ordered_sites h (u := 4*j+r.val) (v := 4*j+s.val) (by omega) (by omega) (er.trans es.symm)
    rw [er] at b
    simpa [flatDist,rowDist,show (4*j+r.val)/4=j by omega,show (4*j+s.val)/4=j by omega,
      show (4*j+r.val)%4=r.val by omega,show (4*j+s.val)%4=s.val by omega,cyclicGap,gap] using b
  constructor
  · intro j hj r ⟨left,right⟩
    rw [mask_bit _ _ _ r.isLt] at left right
    have el := beq_iff_eq.mp left
    have er := beq_iff_eq.mp right
    have hr := r.isLt
    have b := ordered_sites h (u := 4*j+r.val) (v := 4*(j+1)+r.val) (by omega) (by omega)
      (el.trans er.symm)
    rw [el] at b; unfold flatDist cyclicGap gap at b; omega
  · intro hq r ⟨right,left⟩
    rw [mask_bit _ _ _ r.isLt] at right left
    have el := beq_iff_eq.mp left
    have er := beq_iff_eq.mp right
    have hr := r.isLt
    have b := ordered_sites h (u := 4*0+r.val) (v := 4*(q-1)+r.val) (by omega) (by omega)
      (el.trans er.symm)
    rw [el] at b; unfold flatDist cyclicGap gap at b; omega

theorem word_good {c : Nat → Nat} {q : Nat} (hm : ∀ j, j<q → (maskAt c j).val ∈ masks)
    (ha : ∀ j, j+1<q → allowed (maskAt c j).val (maskAt c (j+1)).val)
    (j n prev : Nat) (hn : j+n≤q) (hp : 0<n → allowed prev (maskAt c j).val) :
    goodWord prev (word c j n) := by
  induction n generalizing j prev with
  | zero => trivial
  | succ n ih =>
    refine ⟨hm j (by omega),hp (by omega),ih _ _ (by omega) (fun hn' => ha j (by omega))⟩

theorem word_last (c : Nat → Nat) (j n : Nat) :
    (word c j (n+1)).getLast? = some (maskAt c (j+n)).val := by
  induction n generalizing j with
  | zero => simp [word]
  | succ n ih => simpa [word,List.getLast?_cons,show j+1+n=j+(n+1) by omega] using ih (j+1)

def possibleQ (q : Nat) (gs ss : List Limit) :=
  explore (budget (gs++ss)) (fun w =>
    decide (allowed (w.getLast?.getD 0) (w.head?.getD 0)) &&
      coverSearch (flatDist q) (budget ss) gs (holes 0 w)) q 0 0 []

def finiteCheck (q k : Nat) (gs ss : List Limit) :=
  (List.range (k-1)).all (fun j => ((gs++ss).map Prod.fst).contains (j+2)) &&
  decide ((gs.map Prod.fst).Nodup) &&
  capsOK (flatDist q) (List.range (4*q)) (gs++ss) && !possibleQ q gs ss

theorem finite_lower {q k : Nat} (hq : 1<q) (gs ss : List Limit)
    (check : finiteCheck q k gs ss) : ¬Admits q k := by
  intro a
  obtain ⟨c,h⟩ := torus_sites (by omega) a
  unfold finiteCheck at check
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at check
  obtain ⟨⟨⟨labels,nd⟩,caps⟩,no⟩ := check
  let p := fun v => !(c v == 1)
  have res := residual_accepts (c := c) gs ss (h.pairs.filter p) nd
    (budget_after_filter (capsOK_sound h.pairs caps) p) (by
      intro v hv
      obtain ⟨hv,hn⟩ := List.mem_filter.mp hv
      have ⟨lo,hi⟩ := h.palette v hv
      have ne : c v ≠ 1 := by simpa [p] using hn
      have mem := List.all_eq_true.mp labels (c v-2) (List.mem_range.mpr (by omega))
      simpa [show c v-2+2=c v by omega,List.contains_iff_mem] using mem)
  have holeEq : holes 0 (word c 0 q) = (List.range (4*q)).filter p := by
    simpa [p,List.range_eq_range'] using holes_word c 0 q
  rw [← holeEq] at res
  obtain ⟨hm,ha,hw⟩ := torus_masks h
  have hg := word_good hm ha 0 q 0 (by omega) (fun _ r => by simp)
  have hb := res.1; rw [holes_length] at hb
  have wrap : allowed ((word c 0 q).getLast?.getD 0) ((word c 0 q).head?.getD 0) := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q≠0 by omega)
    rw [word_last]; simpa [word] using hw (by omega)
  have yes := explore_complete (budget (gs++ss)) (fun w =>
     decide (allowed (w.getLast?.getD 0) (w.head?.getD 0)) &&
       coverSearch (flatDist q) (budget ss) gs (holes 0 w))
    (word c 0 q) [] 0 0 hg (by simpa using hb) (by simpa [wrap] using res.2)
  change possibleQ q gs ss = false at no
  simp only [word_length] at yes
  exact Bool.noConfusion (yes.symm.trans no)

theorem exact_of_rejection {q k : Nat} (upper : Admits q (k+1)) (lower : ¬Admits q k) :
    ExactNumber q (k+1) := by
  refine ⟨upper,fun m hm => ?_⟩
  by_cases h : m ≤ k
  · exact False.elim (lower (admits_mono hm h))
  · omega

end FourRow.Paper
