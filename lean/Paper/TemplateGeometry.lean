import Paper.Fixed
import Paper.PairWord

namespace FourRow.Paper

theorem low_bounds (j r : Nat) : low j r≤3 ∧ (low j r=0 ↔ j%2=1 ∧ r%2=1) := by
  unfold low lowTile; split <;> (first | omega | (split <;> omega))

attribute [local instance] finExistsDec
private theorem neighbors4 : ∀j r : Fin 4,low j.val r.val=0 → ∀i : Fin 3,∃b t : Fin 4,
    low b.val t.val=i.val+1 ∧ gap j.val b.val+rowDist r t≤i.val+1 := by native_decide

theorem hole_support {q k} (dvd : 4∣q) {c : Vertex q→Nat} (hc : GraphPackingK k (torusEdge q) c)
    (ext : ExtendsF c) (v : Vertex q) (empty : low v.1.val v.2.val=0) : 4≤c v := by
  by_cases already : 4≤c v
  · exact already
  have positive := (hc.1 v).1
  obtain ⟨s,hs⟩ := dvd
  let j : Fin 4 := ⟨v.1.val%4,by omega⟩
  let i : Fin 3 := ⟨c v-1,by omega⟩
  have z : low j.val v.2.val=0 := by simpa [low,j] using empty
  obtain ⟨b,t,val,close⟩ := neighbors4 j v.2 z i
  let w : Vertex q := (⟨4*(v.1.val/4)+b.val,by have := v.1.isLt; have := b.isLt; omega⟩,t)
  have col : w.1.val%4=b.val%4 := by change (4*(v.1.val/4)+b.val)%4=b.val%4; omega
  have same : low w.1.val w.2.val=c v := by
    change lowTile (w.1.val%4) (t.val%4)=_; rw [col]; change low b.val t.val=_; rw [val]; dsimp [i]; omega
  have colGap : gap v.1.val w.1.val=gap j.val b.val := by
    unfold gap; change v.1.val-(4*(v.1.val/4)+b.val)+(4*(v.1.val/4)+b.val-v.1.val)=_
    dsimp [j]; omega
  have near : torusDist v w≤c v := by
    change min (gap v.1.val w.1.val) _+rowDist v.2 t≤_; rw [colGap]
    change gap j.val b.val+rowDist v.2 t≤c v-1+1 at close; omega
  have ne : v≠w := fun e => by rw [←e,empty] at same; omega
  have eq := ext w (by rw [same]; omega)
  have sep := metricK hc v w ne (eq.trans same).symm; omega

def hits10 (q : Nat) (a : Layout) := (List.range (4*q)).filter fun u => a (u/4) ⟨u%4,by omega⟩ == 10
def num10 {q : Nat} (pos : 0<q) (c : Vertex q→Nat) := (hits10 q (periodic pos c)).length

theorem num10_ring {q} (pos : 0<q) (a : Layout) : num10 pos (@ringColor a q)=(hits10 q a).length := by
  unfold num10 hits10; apply congrArg List.length; apply List.filter_congr; intro u hu
  have lt := List.mem_range.mp hu
  simp [periodic,ringColor,Nat.mod_eq_of_lt (by omega : u/4<q)]

theorem hit_vertex {q} (pos : 0<q) (c : Vertex q→Nat) (v : Vertex q) :
    4*v.1.val+v.2.val ∈ hits10 q (periodic pos c) ↔ c v=10 := by
  have hj := v.1.isLt; have hr := v.2.isLt
  simp [hits10,periodic,show 4*v.1.val+v.2.val<4*q by omega,
    show (4*v.1.val+v.2.val)/4=v.1.val by omega,show (4*v.1.val+v.2.val)%4=v.2.val by omega,Nat.mod_eq_of_lt hj]

theorem single_vertex {q} (pos : 0<q) {c : Vertex q→Nat} (h : num10 pos c=1) :
    ∃v,c v=10 ∧ ∀w,c w=10 → w=v := by
  obtain ⟨k,eq⟩ := List.length_eq_one_iff.mp h
  have mem : k∈hits10 q (periodic pos c) := by rw [eq]; simp
  have hk := List.mem_range.mp (List.mem_filter.mp mem).1
  let v : Vertex q := (⟨k/4,by omega⟩,⟨k%4,by omega⟩)
  have code : 4*v.1.val+v.2.val=k := by dsimp [v]; omega
  refine ⟨v,(hit_vertex pos c v).mp (code.symm ▸ mem),?_⟩
  intro w hw; have m := (hit_vertex pos c w).mpr hw; rw [eq,List.mem_singleton] at m
  apply Prod.ext <;> apply Fin.ext
  · change w.1.val=k/4; have := w.2.isLt; omega
  · change w.2.val=k%4; have := w.2.isLt; omega

theorem zero_nine {q} (pos : 0<q) {c : Vertex q→Nat} (hc : GraphPackingK 10 (torusEdge q) c)
    (hz : num10 pos c=0) : GraphPackingK 9 (torusEdge q) c := by
  refine ⟨fun v => ⟨(hc.1 v).1,?_⟩,hc.2⟩
  have lt := (hc.1 v).2
  have ne : c v≠10 := fun hit => by have n := List.length_pos_of_mem ((hit_vertex pos c v).mpr hit); unfold num10 at hz; omega
  omega

abbrev rowOne : Fin 4 := 1
abbrev rowThree : Fin 4 := 3
def holePoint {q} (pos : 0<q) (j : Nat) (r : Fin 4) : Vertex q := (⟨(2*j+1)%q,Nat.mod_lt _ pos⟩,r)
def pairAt {q} (pos : 0<q) (c : Vertex q→Nat) (j : Nat) : PairGraph.Letter :=
  (c (holePoint pos j rowOne),c (holePoint pos j rowThree))

theorem pair_laws {q} (hq : 10<q) (dvd : 4∣q) {c : Vertex q→Nat} (hc : GraphPackingK 10 (torusEdge q) c)
    (ext : ExtendsF c) : let p := pairAt (by omega) c
    (∀i,4≤(p i).1 ∧ (p i).1≤10 ∧ 4≤(p i).2 ∧ (p i).2≤10 ∧ (p i).1≠(p i).2) ∧
    (∀i h,0<h → PairGraph.compatible (p i) (p (i+h)) h) := by
  let pos : 0<q := by omega
  have dvd2 : 2∣q := Nat.dvd_trans (by decide : 2∣4) dvd
  have base (j : Nat) (r : Fin 4) (odd : r.val%2=1) : 4≤c (holePoint pos j r) := by
    apply hole_support dvd hc ext
    apply (low_bounds _ _).2.mpr
    refine ⟨?_,odd⟩; change ((2*j+1)%q)%2=1; rw [Nat.mod_mod_of_dvd _ dvd2]; omega
  let a := periodic pos c
  have packed : Valid q 10 a := by
    have eq : @ringColor a q=c := funext fun ⟨l,r⟩ => by simp [a,periodic,ringColor,Nat.mod_eq_of_lt l.isLt]
    change GraphPackingK 10 _ _; rwa [eq]
  constructor
  · intro j
    refine ⟨base j 1 (by decide),(hc.1 _).2,base j 3 (by decide),(hc.1 _).2,?_⟩
    intro eq
    have b := metricK hc (holePoint pos j 1) (holePoint pos j 3) (by intro e; exact (by decide : (1 : Fin 4)≠3) (congrArg Prod.snd e)) eq
    have d : torusDist (holePoint pos j 1) (holePoint pos j 3)=2 := by simp [holePoint,torusDist,cyclicGap,gap]; rfl
    rw [d] at b; have := base j 1 (by decide); omega
  · intro j h hp
    have test (r t : Fin 4) (eq : c (holePoint pos j r)=c (holePoint pos (j+h) t)) :
        c (holePoint pos j r)<2*h+rowDist r t := by
      have b := lift_linear hq packed (2*j+1) (2*h) r t (Or.inl (by omega)) (by
        simpa [a,periodic,holePoint,show 2*j+1+2*h=2*(j+h)+1 by omega] using eq)
      simpa [a,periodic,holePoint] using b
    simp only [PairGraph.compatible,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq]
    have each (r t : Fin 4) : c (holePoint pos j r)≠c (holePoint pos (j+h) t) ∨ c (holePoint pos j r)<2*h+rowDist r t :=
      Classical.or_iff_not_imp_left.mpr (fun he => test _ _ (Classical.not_not.mp he))
    exact ⟨⟨⟨each 1 1,each 3 3⟩,each 1 3⟩,each 3 1⟩

end FourRow.Paper
