import Paper.Rank
import Paper.Stream
import Paper.BitCover

namespace FourRow.Paper

def tripleWindows (q : Nat) : List (List Nat) :=
  (List.range q).map fun j => (List.range (4*q)).filter fun v =>
    (List.range 3).any fun t => (j+t)%q==v/4

def tripleCert (q : Nat) :=
  let xs := List.range (4*q)
  let ws := tripleWindows q
  decide (ws.flatten.mergeSort (·≤·) = (xs++xs++xs).mergeSort (·≤·)) &&
    decide (ws.length=q) && ws.all (fun w => atMost (flatDist q) 2 2 w)

private theorem count_sum_bound (f : α→ Nat) (l : List α) (k : Nat)
    (bound : ∀v ∈ l, f v≤k) : (l.map f).sum≤k*l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := bound a (by simp); have ht := ih (fun b hb => bound b (by simp [hb]))
    simp [Nat.mul_succ]; omega

theorem two_capacity {q : Nat} {c : Nat→Nat}
    (hp : (List.range (4*q)).Pairwise (fun u v => c u=c v → c u<flatDist q u v))
    (cert : tripleCert q) : occ c (List.range (4*q)) 2 ≤ 2*q/3 := by
  let xs := List.range (4*q)
  let ws := tripleWindows q
  let p := fun u => c u==2
  simp only [tripleCert,Bool.and_eq_true,decide_eq_true_eq] at cert
  obtain ⟨⟨eq,len⟩,tests⟩ := cert
  have perm : ws.flatten.Perm (xs++xs++xs) := by
    apply (List.mergeSort_perm ws.flatten (fun a b => decide (a≤b))).symm.trans
    change (ws.flatten.mergeSort (fun a b => decide (a≤b))) = _ at eq
    rw [eq]; exact List.mergeSort_perm _ _
  have count := perm.countP_eq p
  have small : ∀w∈ws,w.countP p≤2 := by
    intro w hw
    have check := List.all_eq_true.mp tests w hw
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hw
    exact atMost_sound (hp.filter _) check
  have b := count_sum_bound _ _ _ small
  rw [←List.countP_flatten] at b
  rw [count] at b
  simp only [List.countP_append] at b
  change ws.length=q at len
  change occ c xs 2 ≤ 2*q/3; change xs.countP p ≤ _
  omega

def baseCaps (q : Nat) (gs : List Limit) :=
  tripleCert q && gs.all (fun g => if g.1=2 then decide (2*q/3≤g.2)
    else rooted (fun u v => decide (g.1<flatDist q u v)) g.2 (List.range (4*q)))

theorem baseCaps_sound {q : Nat} {c : Nat→Nat} {gs : List Limit}
    (hp : (List.range (4*q)).Pairwise (fun u v => c u=c v → c u<flatDist q u v))
    (hc : baseCaps q gs) : ∀g∈gs,occ c (List.range (4*q)) g.1≤g.2 := by
  intro g hg
  simp only [baseCaps,Bool.and_eq_true] at hc
  have e := List.all_eq_true.mp hc.2 g hg
  by_cases two : g.1=2
  · rw [two]; exact Nat.le_trans (two_capacity hp hc.1) (by simpa [two] using e)
  · simp only [if_neg two] at e
    apply rooted_sound (fun v => c v==g.1) _ e
    apply hp.imp; intro u v he a b
    have l := beq_iff_eq.mp a; have r := beq_iff_eq.mp b
    exact decide_eq_true (l ▸ he (l.trans r.symm))

end FourRow.Paper
