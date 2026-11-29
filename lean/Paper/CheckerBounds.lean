import Paper.CheckerRigidity
import Paper.Rank

namespace FourRow.Paper

theorem physical_sites {q k : Nat} (hq : 0<q) {c : Vertex q→Nat}
    (hc : GraphPackingK k (torusEdge q) c) : OnSites (flatDist q) (flatWindow hq c 0)
      (List.range (4*q)) 1 k := by
  constructor
  · intro u _; exact hc.1 _
  · apply List.pairwise_iff_getElem.mpr
    intro u v hu hv lt he
    simp only [List.length_range] at hu hv
    simp only [List.getElem_range] at he ⊢
    let V (i : Nat) : Vertex q := (⟨i/4%q,Nat.mod_lt _ hq⟩,⟨i%4,by omega⟩)
    have eu := Nat.mod_eq_of_lt (show u/4<q by omega)
    have ev := Nat.mod_eq_of_lt (show v/4<q by omega)
    have ne : V u≠V v := by
      intro eq
      have a : u/4%q=v/4%q := congrArg (fun p : Vertex q => p.1.val) eq
      have b : u%4=v%4 := congrArg (fun p : Vertex q => p.2.val) eq
      rw [eu,ev] at a; omega
    have b := metricK hc (V u) (V v) ne (by simpa [V,flatWindow,periodic] using he)
    simpa [V,flatDist,flatWindow,periodic,torusDist,eu,ev] using b

def checkerCheck (q : Nat) (cs : List Limit) :=
  decide (budget cs<2*q) && (List.range 9).all (fun j => (cs.map Prod.fst).contains (j+2)) &&
    [5,10].all (fun a =>
      let xs := holes 0 (sample (checker a) 0 q)
      decide (xs.length=2*q) && fastCaps (flatDist q) xs cs)

theorem no_ten_by_checker (cert : RejectsPatterns) {q : Nat} (hq : 11≤q) (cs : List Limit)
    (h : checkerCheck q cs) : ¬Admits q 10 := by
  intro adm
  obtain ⟨c,hc⟩ := adm
  obtain ⟨b,hb,_,dom⟩ := maximal_first hc (by decide)
  obtain ⟨a,ha,field⟩ := checker_stream cert hq hb dom
  let f := flatWindow (by omega : 0<q) b 0
  let p := fun v => !(f v==1)
  have pack := physical_sites (by omega) hb
  let free := holes 0 (sample (checker a) 0 q)
  have equality : free=(List.range (4*q)).filter p := by
    have F : stream (by omega : 0<q) b=checker a := funext field
    have e := holes_word f 0 q
    change holes 0 (word (flatWindow _ b 0) 0 q)=_ at e
    rw [word_stream,F] at e
    simpa [List.range_eq_range',f,p,free] using e
  simp only [checkerCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨deficit,labels⟩,both⟩ := h
  have eval := List.all_eq_true.mp both a (by simpa [doubled] using ha)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at eval
  change free.length=2*q ∧ fastCaps (flatDist q) free cs at eval
  have lb : free.length≤total f free cs := by
    apply length_le_total
    intro v hv
    rw [equality] at hv
    obtain ⟨hv,ne⟩ := List.mem_filter.mp hv
    have p' : f v≠1 := by simpa [p] using ne
    have pal : 1≤f v ∧ f v≤10 := pack.palette _ hv
    have inc := List.all_eq_true.mp labels (f v-2) (List.mem_range.mpr (by omega))
    simpa [show f v-2+2=f v by omega,List.contains_iff_mem] using inc
  have hp : free.Pairwise (fun u v => f u=f v → f u<flatDist q u v) := by
    rw [equality]; exact pack.pairs.filter _
  have ub := total_le_budget cs (fastCaps_sound hp eval.2)
  omega

private theorem twentyTwoCap : checkerCheck 22 [(2,10),(3,10),(4,5),(5,5),(6,3),(7,3),
    (8,2),(9,2),(10,2)] := by native_decide
private theorem thirtyCap : checkerCheck 30 [(2,14),(3,14),(4,7),(5,7),(6,4),(7,4),
    (8,3),(9,3),(10,2)] := by native_decide

theorem exceptions_from_checks (cert : RejectsPatterns) : ExactNumber 22 11 ∧ ExactNumber 30 11 :=
  ⟨exact_of_rejection (finite_table_upper (q := 22) (by decide) (by decide))
      (no_ten_by_checker cert (by decide) _ twentyTwoCap),
   exact_of_rejection (finite_table_upper (q := 30) (by decide) (by decide))
      (no_ten_by_checker cert (by decide) _ thirtyCap)⟩

end FourRow.Paper
