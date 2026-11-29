import Paper.Normalize
import Paper.GlobalCaps
import Paper.CheckerBounds

namespace FourRow.Paper

def priorOK (older prev : Option Nat) (a : Nat) :=
  prev.elim true (fun p => decide (allowed p a) &&
    older.elim true (fun b => decide (dominated3 b p a)))

def domTree (limit : Nat) (test : List Nat→Bool) :
    Nat→Nat→Option Nat→Option Nat→List Nat→Bool
  | 0, used, _, _, rev => decide (used≤limit) && test rev.reverse
  | n+1, used, older, prev, rev => decide (used+2*(n+1)≤limit) && masks.any (fun a =>
      priorOK older prev a && domTree limit test n (used+(holeRows a).length) prev (some a) (a::rev))

theorem domTree_complete (m : Nat→Nat) (ma : ∀j,m j∈masks)
    (adj : ∀j,allowed (m j) (m (j+1))) (dom : ∀j,dominated3 (m j) (m (j+1)) (m (j+2)))
    (limit : Nat) (test : List Nat→Bool) (j n used : Nat) (o p : Option Nat) (rev : List Nat)
    (old : ∀b,o=some b → 2≤j ∧ b=m (j-2)) (prev : ∀a,p=some a → 1≤j ∧ a=m (j-1))
    (enough : used+cost (sample m j n)≤limit) (yes : test (rev.reverse++sample m j n)) :
    domTree limit test n used o p rev := by
  induction n generalizing j used o p rev with
  | zero => simpa [domTree,sample,cost] using And.intro enough yes
  | succ n ih =>
    have minHoles (t l : Nat) : 2*l≤cost (sample m t l) := by
      induction l generalizing t with
      | zero => simp [cost,sample]
      | succ l il =>
        have hm := ma t
        have two : 2≤(holeRows (m t)).length := by
          simp [masks] at hm; rcases hm with e|e|e|e|e|e|e <;> rw [e] <;> decide
        have rest := il (t+1); change 2*(l+1)≤(holeRows (m t)).length+cost (sample m (t+1) l); omega
    have lo := minHoles j (n+1)
    simp only [domTree,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq]
    refine ⟨by omega,m j,ma j,?_,?_⟩
    · cases p with
      | none => rfl
      | some a =>
        obtain ⟨hj,rfl⟩ := prev a rfl
        have aa : allowed (m (j-1)) (m j) := by simpa [show j-1+1=j by omega] using adj (j-1)
        cases o with
        | none => simp [priorOK,aa,Option.elim]
        | some b =>
          obtain ⟨ho,rfl⟩ := old b rfl
          have bb : dominated3 (m (j-2)) (m (j-1)) (m j) := by
            simpa [show j-2+1=j-1 by omega,show j-2+2=j by omega] using dom (j-2)
          simp [priorOK,aa,bb,Option.elim]
    · apply ih (j+1) (used+(holeRows (m j)).length) p (some (m j)) (m j::rev)
      · intro b eq; obtain ⟨lt,he⟩ := prev b eq; exact ⟨by omega,by simpa [show j+1-2=j-1 by omega] using he⟩
      · intro a eq; cases eq; simp
      · change used+((holeRows (m j)).length+cost (sample m (j+1) n))≤limit at enough
        omega
      · simpa [sample] using yes

def cyclicFirst (q : Nat) (w : List Nat) :=
  let get := fun j => w[j%q]?.getD 0
  (List.range q).all fun j =>
    decide (allowed (get j) (get (j+1))) && decide (dominated3 (get j) (get (j+1)) (get (j+2)))

theorem view_cyclic {q} (hq : 2<q) {c : Vertex q→Nat} (dom : ∀v,Dominated c v)
    (adj : ∀j, allowed (stream (by omega) c j) (stream (by omega) c (j+1))) :
    cyclicFirst q (view (by omega) c) := by
  have pos : 0<q := by omega
  have val (j : Nat) : ((view pos c)[j%q]?.getD 0) = stream pos c j := by
    unfold view; rw [sample_get _ _ _ _ (Nat.mod_lt _ pos)]
    simp [stream,maskAt,flatWindow,periodic]
  apply List.all_eq_true.mpr
  intro j _
  simp only [val,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨adj j,stream_dominated hq dom j⟩

def narrowCover (d : Distance) (s : Nat) (gs : List Limit) (xs : List Nat) :=
  bitSearch d s (narrow d xs gs) xs

theorem narrowCover_sound {d : Distance} {s : Nat} {c : Nat→Nat} {xs : List Nat}
    (gs : List Limit) (hp : xs.Pairwise (fun u v => c u=c v → c u<d u v))
    (nd : (gs.map Prod.fst).Nodup) (bounds : ∀g∈gs,occ c xs g.1≤g.2)
    (le : xs.length≤s+total c xs gs) : narrowCover d s gs xs := by
  apply bitSearch_complete _ _ _ c hp
  · simpa [narrow,List.map_map,Function.comp_def] using nd
  · intro p pp; obtain ⟨g,gg,rfl⟩ := List.mem_map.mp pp
    exact tighten_sound hp _ (bounds g gg)
  · simpa [narrow,total,List.map_map,Function.comp_def] using le

def canonicalReject (q k : Nat) (gs ss : List Limit) :=
  (List.range (k-1)).all (fun i => ((gs++ss).map Prod.fst).contains (i+2)) &&
  decide ((gs.map Prod.fst).Nodup) && baseCaps q (gs++ss) &&
  !domTree (budget (gs++ss)) (fun w => cyclicFirst q w && canonicalWord q w &&
      narrowCover (flatDist q) (budget ss) gs (holes 0 w)) q 0 none none []

theorem canonical_lower {q k : Nat} (hk : 1≤k) (hq : k<q) (big : 2<q) (gs ss : List Limit)
    (test : canonicalReject q k gs ss) : ¬Admits q k := by
  intro adm
  have pos : 0<q := by omega
  obtain ⟨c,hc,dom,canonical⟩ := minimal_coloring pos hk adm
  let f := flatWindow pos c 0
  let m := stream pos c
  let w := view pos c
  let p := fun v => !(f v==1)
  have h := physical_sites pos hc
  simp only [canonicalReject,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at test
  obtain ⟨⟨⟨labels,nd⟩,capacity⟩,no⟩ := test
  have global := baseCaps_sound h.pairs capacity
  have H (j : Nat) := linear_masks (window_sites hq hc j 2)
  have maskOk (j : Nat) : m j∈masks := by simpa [m,shift_mask] using (H j).1 0 (by decide)
  have adj (j : Nat) : allowed (m j) (m (j+1)) := by simpa [m,shift_mask] using (H j).2 0 (by decide)
  have wd : ∀j,dominated3 (m j) (m (j+1)) (m (j+2)) := stream_dominated big dom
  have eq : holes 0 w=(List.range (4*q)).filter p := by
    have e := holes_word f 0 q
    change holes 0 (word (flatWindow _ c 0) 0 q)=_ at e; rw [word_stream] at e
    simpa [w,view,p,f,List.range_eq_range'] using e
  let free := holes 0 w
  have hp : free.Pairwise (fun u v => f u=f v → f u<flatDist q u v) := by rw [show free=_ from eq]; exact h.pairs.filter _
  have bounds : ∀g∈gs++ss,occ f free g.1≤g.2 := by rw [show free=_ from eq]; exact budget_after_filter global p
  have cover : ∀v∈free,f v∈(gs++ss).map Prod.fst := by
    intro v hv; rw [show free=_ from eq] at hv
    obtain ⟨mem,flag⟩ := List.mem_filter.mp hv
    have ne : f v≠1 := by simpa [p] using flag
    have pal : 1≤f v ∧ f v≤k := h.palette _ mem
    have l := List.all_eq_true.mp labels (f v-2) (List.mem_range.mpr (by omega))
    simpa [show f v-2+2=f v by omega,List.contains_iff_mem] using l
  have le := length_le_total cover
  have ub := total_le_budget (gs++ss) bounds
  have single := total_le_budget ss (fun u hu => bounds u (by simp [hu]))
  have parts : total f free (gs++ss)=total f free gs+total f free ss := by simp [total,sum_join]
  have good := narrowCover_sound (s := budget ss) gs hp nd (fun u hu => bounds u (by simp [hu])) (by omega)
  have enough : cost w ≤ budget (gs++ss) := by rw [← holes_length 0]; exact Nat.le_trans le ub
  have cyc := view_cyclic big dom adj
  have yes := domTree_complete m maskOk adj wd (budget (gs++ss)) (fun z => cyclicFirst q z &&
    canonicalWord q z && narrowCover (flatDist q) (budget ss) gs (holes 0 z)) 0 q 0 none none []
    (by simp) (by simp) (by simpa [w,view,m] using enough) (by
      change (cyclicFirst q w && canonicalWord q w && narrowCover (flatDist q) (budget ss) gs (holes 0 w))=true
      simp only [Bool.and_eq_true]; exact ⟨⟨cyc,canonical⟩,good⟩)
  exact Bool.noConfusion (yes.symm.trans no)

end FourRow.Paper
