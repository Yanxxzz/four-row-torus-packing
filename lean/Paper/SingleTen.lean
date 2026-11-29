import Paper.TemplateGeometry

namespace FourRow.Paper

theorem high_hole {q} {c : Vertex q→Nat} (ext : ExtendsF c) (v : Vertex q) (high : 3<c v) :
    v.1.val%2=1 ∧ v.2.val%2=1 := by
  apply (low_bounds _ _).2.mp
  by_cases e : low v.1.val v.2.val=0
  · exact e
  · have a := ext v e; have b := (low_bounds v.1.val v.2.val).1; omega

theorem one_ten_forces_period {q : Nat} (hq : 16≤q) (dvd : 4∣q) {c : Vertex q→Nat}
    (hc : GraphPackingK 10 (torusEdge q) c) (ext : ExtendsF c) (one : num10 (by omega) c=1) : 16∣q := by
  let pos : 0<q := by omega
  obtain ⟨v,hit,unique⟩ := single_vertex pos one
  obtain ⟨vc,vr⟩ := high_hole ext v (by omega)
  let n := q/2
  let j := v.1.val/2
  let p (i : Nat) := pairAt pos c (j+i)
  obtain ⟨d,dq⟩ := dvd
  have qn : q=2*n := by dsimp [n]; omega
  have jv : 2*j+1=v.1.val := by dsimp [j]; omega
  obtain ⟨range,sep⟩ := pair_laws (by omega : 10<q) ⟨d,dq⟩ hc ext
  have periodicity (i : Nat) : p (i+n)=p i := by
    simp [p,pairAt,holePoint,show 2*(j+(i+n))+1=2*(j+i)+1+q by omega]
  have mark : p 0∈PairGraph.marked := by
    have geom := range j
    have loc (r : Fin 4) (rr : v.2=r) : holePoint pos j r=v := Prod.ext
      (Fin.ext (by change (2*j+1)%q=v.1.val; rw [jv,Nat.mod_eq_of_lt v.1.isLt])) rr.symm
    apply PairGraph.marked_mem
    have rows := v.2.isLt
    by_cases top : v.2=1
    · have h : (pairAt pos c j).1=10 := (congrArg c (loc 1 top)).trans hit
      change ((_ = 10 ∧ _ ∧ _) ∨ _); left; simpa [p] using (show (pairAt pos c j).1=10 ∧ 4≤(pairAt pos c j).2 ∧ (pairAt pos c j).2≤9 by omega)
    · have bot : v.2=3 := Fin.ext (by have no : v.2.val≠1 := fun e => top (Fin.ext e); change v.2.val=3; omega)
      have h : (pairAt pos c j).2=10 := (congrArg c (loc 3 bot)).trans hit
      right; simpa [p] using (show (pairAt pos c j).2=10 ∧ 4≤(pairAt pos c j).1 ∧ (pairAt pos c j).1≤9 by omega)
  have norm (i : Nat) (lo : 0<i) (hi : i<n) : p i∈PairGraph.ordinary := by
    have col : ∀r : Fin 4,c (holePoint pos (j+i) r)≠10 := by
      intro r eq; have e := congrArg (fun u : Vertex q => u.1.val) (unique _ eq)
      change (2*(j+i)+1)%q=v.1.val at e
      rw [show 2*(j+i)+1=v.1.val+2*i by omega] at e
      exact (arc_bound v.1.val (2*i) v.1.isLt (by omega)).2 (by omega) e.symm
    have left : (p i).1≠10 := col 1; have right : (p i).2≠10 := col 3
    have g := range (j+i); change 4≤(p i).1 ∧ (p i).1≤10 ∧ 4≤(p i).2 ∧ (p i).2≤10 ∧ (p i).1≠(p i).2 at g
    exact (PairGraph.ordinary_mem (a := (p i).1) (b := (p i).2)).mpr ⟨g.1,by omega,g.2.2.1,by omega,g.2.2.2.2⟩
  have dv := PairGraph.single_cycle (p := p) (n := n) (by omega) (by omega) (fun i h hp => by
    simpa [p,Nat.add_assoc] using sep (j+i) h hp) periodicity mark norm
  obtain ⟨s,e⟩ := dv; exact ⟨s,by omega⟩

/-- Four consecutive hole pairs contain a nine in every periodic completion. -/
theorem four_pairs {q : Nat} (hq : 12≤q) (dvd : 4∣q) {c : Vertex q→Nat}
    (hc : GraphPackingK 9 (torusEdge q) c) (ext : ExtendsF c) (j : Nat) :
    ∃i : Fin 4, (pairAt (by omega) c (j+i.val)).1=9 ∨ (pairAt (by omega) c (j+i.val)).2=9 := by
  let pos : 0<q := by omega
  let a : Vertex q := (⟨(2*j)%q,Nat.mod_lt _ pos⟩,0)
  obtain ⟨t,r,h⟩ := origin_anchor (by omega : 10≤q) (packed_image hc a false false)
  let z : Vertex q := (⟨(2*j+t.val)%q,Nat.mod_lt _ pos⟩,r)
  have hit : c z=9 := by
    simpa [z,a,periodic,moved,axis,flip,turn,Nat.mod_add_mod,Nat.add_mod_mod,Nat.add_comm,Nat.mod_eq_of_lt r.isLt] using h
  obtain ⟨co,ro⟩ := high_hole ext z (by omega)
  have dvd2 : 2∣q := Nat.dvd_trans (by decide : 2∣4) dvd
  change ((2*j+t.val)%q)%2=1 at co; rw [Nat.mod_mod_of_dvd _ dvd2] at co
  have ht := t.isLt; have hr := r.isLt; change r.val%2=1 at ro
  let i : Fin 4 := ⟨t.val/2,by omega⟩
  have col : 2*(j+i.val)+1=2*j+t.val := by dsimp [i]; omega
  refine ⟨i,?_⟩
  by_cases top : r=1
  · left; subst r; simpa [pairAt,holePoint,z,col] using hit
  · have bot : r=3 := Fin.ext (by have no : r.val≠1 := fun e => top (Fin.ext e); change r.val=3; omega)
    right; subst r; simpa [pairAt,holePoint,z,col] using hit

end FourRow.Paper
