import Paper.SmallCount

namespace FourRow.Paper.SmallCount

/-- The h available singleton labels give h equipotent branches. -/
def grouped : List (List Move) → Nat → Nat → Nat
  | [], _, _ => 1
  | opts::tail, mask, h =>
    (opts.map (fun m => if mask.testBit m.bit then 0 else grouped tail (mask ||| m.blocked) h)).sum +
    (if h=0 then 0 else h * grouped tail mask (h-1))

private def table (q : Nat) (low xs : List Nat) :=
  xs.map (fun u => low.map (moveFor q u))

private theorem misses {q u v i j : Nat} (hi : i<16) (hj : j<16) (ne : i≠j) :
    (moveFor q u i).blocked.testBit (key v j)=false := by
  cases h : (moveFor q u i).blocked.testBit (key v j) with
  | false => rfl
  | true => exact False.elim (ne ((bans_spec hi hj _).mp h).2.1)

private theorem drop_one (xs : List Nat) (nd : xs.Nodup) (a : Nat→Bool) (i : Nat)
    (hi : i∈xs) (ai : a i=true) :
    xs.countP (fun j => a j && !(j==i)) + 1=xs.countP a := by
  induction xs with
  | nil => simp at hi
  | cons x tail ih =>
    have ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hi with rfl|mem
    · have same : tail.filter (fun j => a j && !(j==i))=tail.filter a := by
        apply List.filter_congr
        intro j hj; have ne : j≠i := fun h => fresh (h ▸ hj)
        simp [ne]
      have eq := congrArg List.length same
      simp only [← List.countP_eq_length_filter] at eq
      simp [List.countP_cons,ai,eq]
    · have ne : x≠i := fun h => fresh (h ▸ mem)
      have eq := ih rest mem
      cases ah : a x <;> simp [List.countP_cons,ne,ah] at * <;> omega

private theorem weighted_sum (xs : List Nat) (a : Nat→Bool) (f : Nat→Nat) (K : Nat)
    (each : ∀ i∈xs, f i=if a i then K else 0) : (xs.map f).sum=xs.countP a*K := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
    have t := ih (fun j hj => each _ (List.mem_cons_of_mem x hj))
    cases hx : a x <;> simp [List.countP_cons,each x (by simp),hx,t,Nat.succ_mul,Nat.add_comm]

private def Align (low high xs : List Nat) (m b : Nat) (a : Nat→Bool) :=
  (∀v∈xs,∀i∈low, m.testBit (key v i)=b.testBit (key v i)) ∧
  (∀v∈xs,∀i∈high, m.testBit (key v i)= !(a i))

private theorem sum_join (xs ys : List Nat) : (xs++ys).sum=xs.sum+ys.sum := by
  induction xs with
  | nil => simp
  | cons x tail ih => simp [ih,Nat.add_assoc]

private theorem combine (q : Nat) (low high xs : List Nat) (split : labels=low++high)
    (distinct : ∀i∈low,∀j∈high,i≠j) (nd : high.Nodup)
    (bounded : ∀v∈xs,v<4*q)
    (diam : ∀u∈xs,∀v∈xs,∀i∈high,flatDist q u v≤i)
    (m b : Nat) (a : Nat→Bool) (align : Align low high xs m b a) :
    count (plan q xs) m=grouped (table q low xs) b (high.countP a) := by
  have bound {i} (hi : i∈low ∨ i∈high) : i<16 := by
    have mem : i∈labels := by rw [split]; exact List.mem_append.mpr hi
    simp [labels] at mem; omega
  induction xs generalizing m b a with
  | nil => rfl
  | cons u tail ih =>
    have sub {v} (h : v∈tail) : v∈u::tail := List.mem_cons_of_mem u h
    have bu (v) (h : v∈tail) := bounded v (sub h)
    have ds (x) (hx : x∈tail) (y) (hy : y∈tail) := diam x (sub hx) y (sub hy)
    let f := fun i => if m.testBit (key u i) then 0 else count (plan q tail) (m ||| (moveFor q u i).blocked)
    let K := grouped (table q low tail) b (high.countP a-1)
    have atLow (i : Nat) (li : i∈low) : f i =
        (if b.testBit (key u i) then 0 else grouped (table q low tail) (b ||| (moveFor q u i).blocked) (high.countP a)) := by
      simp only [f,align.1 u (by simp) i li]; split
      · rfl
      · apply ih bu ds
        constructor
        · intro v hv j hj; simp [Nat.testBit_or,align.1 v (sub hv) j hj]
        · intro v hv j hj
          simp [Nat.testBit_or,align.2 v (sub hv) j hj,misses (bound (.inl li)) (bound (.inr hj)) (distinct i li j hj)]
    have atHigh (i : Nat) (hi : i∈high) : f i=if a i then K else 0 := by
      simp only [f,align.2 u (by simp) i hi]
      cases active : a i with
      | false => rfl
      | true =>
        let next := fun j => a j && !(j==i)
        have loss := drop_one high nd a i hi active
        have sz : high.countP next=high.countP a-1 := by dsimp [next]; omega
        change count _ _=grouped _ _ (high.countP a-1)
        rw [← sz]; apply ih bu ds
        constructor
        · intro v hv j hj
          simp [Nat.testBit_or,align.1 v (sub hv) j hj,misses (bound (.inr hi)) (bound (.inl hj)) (Ne.symm (distinct j hj i hi))]
        · intro v hv j hj
          by_cases eq : j=i
          · subst j
            have hits : (moveFor q u i).blocked.testBit (key v i)=true :=
              (bans_spec (bound (.inr hi)) (bound (.inr hi)) _).mpr
                ⟨List.mem_range.mpr (bu _ hv),rfl,diam _ (by simp) _ (sub hv) _ hi⟩
            simp [Nat.testBit_or,hits,next]
          · simp [Nat.testBit_or,align.2 v (sub hv) j hj,next,eq,misses (bound (.inr hi)) (bound (.inr hj)) (Ne.symm eq)]
    have merged := weighted_sum high a f K atHigh
    simp only [plan,table,List.map_cons,count,grouped,options,split,List.map_append,sum_join,List.map_map,Function.comp_def]
    apply congr (congrArg Nat.add ?_) ?_
    · exact congrArg List.sum (List.map_congr_left atLow)
    · change (high.map f).sum=_
      rw [merged]
      split
      next h => simp [h]
      next => rfl

def singletonTotal (q : Nat) (low high : List Nat) :=
  grouped (table q low (List.range (4*q))) 0 high.length

theorem singleton_total {q : Nat} (low high : List Nat) (split : labels=low++high)
    (distinct : ∀i∈low,∀j∈high,i≠j) (nd : high.Nodup)
    (diam : ∀u v : Fin (4*q),∀i∈high,flatDist q u.val v.val≤i) :
    total q=singletonTotal q low high := by
  have result := combine q low high (List.range (4*q)) split distinct nd
    (fun _ => List.mem_range.mp) (fun u hu v hv => diam ⟨u,List.mem_range.mp hu⟩ ⟨v,List.mem_range.mp hv⟩)
    0 0 (fun _ => true) ⟨by simp,by simp⟩
  simpa [total,singletonTotal] using result

end FourRow.Paper.SmallCount
