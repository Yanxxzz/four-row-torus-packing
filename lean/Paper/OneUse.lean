import Paper.Defect

namespace FourRow.Paper

theorem single_attainable {q : Nat} (hq : 16≤q) (dvd : 4∣q) : Attains q (by omega) 1 ↔ 16∣q := by
  constructor
  · rintro ⟨c,hc,ext,num⟩; exact one_ten_forces_period hq dvd hc ext num
  · intro dv; let pos : 0<q := by omega
    have e := (fixed_defect hq dvd).1; rw [if_pos dv] at e
    obtain ⟨c,hc,ext,zero⟩ := e
    have nine := zero_nine pos hc zero
    let hole : Vertex q := (⟨1,by omega⟩,1)
    let d (v : Vertex q) := if v=hole then 10 else c v
    have marked (v : Vertex q) : d v=10 ↔ v=hole := by
      by_cases same : v=hole <;> simp [d,same,show c v≠10 by have := (nine.1 v).2; omega]
    refine ⟨d,⟨fun v => by by_cases same : v=hole <;> simp [d,same,hc.1],?_⟩,?_,?_⟩
    · intro u v ne eq n path
      have miss : u≠hole := fun h => ne (h.trans ((marked v).mp (eq.symm.trans ((marked u).mpr h))).symm)
      have other : v≠hole := fun h => miss ((marked u).mp (eq.trans ((marked v).mpr h)))
      simpa [d,miss] using hc.2 u v ne (by simpa [d,miss,other] using eq) n path
    · intro v nz
      have away : v≠hole := fun e => nz (by rw [e]; change low 1 1=0; decide)
      simpa [d,away] using ext v nz
    · unfold num10 hits10
      have same : ∀u∈List.range (4*q), (periodic pos d (u/4) ⟨u%4,by omega⟩ == 10)=(u==5) := by
        intro u hu; have lt := List.mem_range.mp hu
        let v : Vertex q := (⟨(u/4)%q,Nat.mod_lt _ pos⟩,⟨u%4,by omega⟩)
        have eq : v=hole ↔ u=5 := by
          constructor
          · intro a; have col := congrArg (fun p : Vertex q => p.1.val) a; have row := congrArg (fun p : Vertex q => p.2.val) a
            change (u/4)%q=1 at col; change u%4=1 at row; rw [Nat.mod_eq_of_lt (by omega : u/4<q)] at col; omega
          · rintro rfl; refine Prod.ext ?_ rfl; apply Fin.ext; exact Nat.mod_eq_of_lt (by omega : 1<q)
        change (d v==10)=(u==5); exact Bool.eq_iff_iff.mpr (by simpa only [beq_iff_eq,marked] using eq)
      rw [List.filter_congr same,show 4*q=6+(4*q-6) by omega,List.range_add,List.filter_append]
      have empty : (((List.range (4*q-6)).map (6+·)).filter (·==5))=[] := by
        apply List.filter_eq_nil_iff.mpr; intro v hv; obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv; simp; omega
      rw [empty,List.append_nil]; decide

end FourRow.Paper
