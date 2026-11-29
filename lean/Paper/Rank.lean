import Paper.Budget

namespace FourRow.Paper

/-- Heights in an acyclic graph on the sites in their listed order. An edge
    is present whenever two sites can share the label under consideration. -/
def ranks (ok : Nat → Nat → Bool) : List Nat → List (Nat × Nat)
  | [] => []
  | v::xs =>
    let tail := ranks ok xs
    (v,1+tail.foldl (fun b x => if ok v x.1 then max b x.2 else b) 0)::tail

def rankTest (ok : Nat→Nat→Bool) (b : Nat) (xs : List Nat) :=
  let t := ranks ok xs
  decide (t.map Prod.fst=xs) && t.all (fun x => decide (1≤x.2 ∧ x.2≤b)) &&
    decide (t.Pairwise (fun x y => ok x.1 y.1 → y.2<x.2))

private theorem countdown (t : List (Nat × Nat)) (p : Nat→Bool) (b : Nat)
    (height : ∀ x ∈ t, p x.1 → 1≤x.2 ∧ x.2≤b)
    (decr : t.Pairwise (fun x y => p x.1 → p y.1 → y.2<x.2)) :
    (t.map Prod.fst).countP p ≤ b := by
  induction t generalizing b with
  | nil => simp
  | cons a ts ih =>
    obtain ⟨step,rest⟩ := List.pairwise_cons.mp decr
    by_cases first : p a.1
    · have ha := height a (by simp) first
      have smaller := ih (a.2-1) (fun x hx px => by
        have lo := (height x (by simp [hx]) px).1
        have hi := step x hx first px
        omega) rest
      simp only [List.map_cons,List.countP_cons_of_pos first]; omega
    · simpa [first] using ih b (fun x hx px => height x (by simp [hx]) px) rest

theorem rankTest_sound {ok : Nat→Nat→Bool} {b : Nat} {xs : List Nat} (p : Nat→Bool)
    (h : xs.Pairwise (fun u v => p u → p v → ok u v)) (test : rankTest ok b xs) :
    xs.countP p ≤ b := by
  simp only [rankTest,Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨ids,bounds⟩,order⟩ := test
  rw [←ids] at h ⊢
  have hp := List.pairwise_map.mp h
  apply countdown _ _ _ (fun x hx _ => of_decide_eq_true (List.all_eq_true.mp bounds x hx))
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt pi pj
  exact List.pairwise_iff_getElem.mp order i j hi hj lt
    (List.pairwise_iff_getElem.mp hp i j hi hj lt pi pj)

/-- Fix the least member of the color class. Rank only sites compatible with
    that member. In particular the closing seam is included in every rank test. -/
def rooted (ok : Nat→Nat→Bool) (b : Nat) : List Nat → Bool
  | [] => true
  | v::vs => decide (0<b) && rankTest ok (b-1) (vs.filter (ok v)) && rooted ok b vs

theorem rooted_sound {ok : Nat→Nat→Bool} {b : Nat} {xs : List Nat} (p : Nat→Bool)
    (h : xs.Pairwise (fun u v => p u → p v → ok u v)) (test : rooted ok b xs) :
    xs.countP p ≤ b := by
  induction xs with
  | nil => simp
  | cons v vs ih =>
    obtain ⟨hv,ht⟩ := List.pairwise_cons.mp h
    simp only [rooted,Bool.and_eq_true,decide_eq_true_eq] at test
    obtain ⟨⟨pos,rank⟩,rest⟩ := test
    by_cases pv : p v
    · have less := rankTest_sound p (ht.filter _) rank
      rw [List.countP_filter] at less
      have same : vs.countP (fun w => p w && ok v w) = vs.countP p :=
        List.countP_congr fun w hw => by
          simp only [Bool.and_eq_true]; exact ⟨And.left,fun pw => ⟨pw,hv w hw pv pw⟩⟩
      rw [same] at less; simp [pv]; omega
    · simpa [pv] using ih ht rest

def fastCaps (d : Distance) (xs : List Nat) (gs : List Limit) :=
  gs.all fun g => rooted (fun u v => decide (g.1<d u v)) g.2 xs

theorem fastCaps_sound {d : Distance} {xs : List Nat} {c : Nat→Nat}
    (h : xs.Pairwise (fun u v => c u=c v → c u<d u v)) {gs : List Limit} (hc : fastCaps d xs gs)
    (g : Limit) (hg : g ∈ gs) : occ c xs g.1 ≤ g.2 := by
  apply rooted_sound (fun v => c v==g.1) _ (List.all_eq_true.mp hc g hg)
  apply h.imp
  intro u v he pu pv
  have a : c u=g.1 := beq_iff_eq.mp pu
  have b : c v=g.1 := beq_iff_eq.mp pv
  exact decide_eq_true (a ▸ he (a.trans b.symm))

end FourRow.Paper
