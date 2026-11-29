import Paper.TemplateGeometry

namespace FourRow.Paper

def projection {q} (v : Vertex q) : Vertex 4 := (⟨v.1.val%4,by omega⟩,v.2)
def tagAt {q} (v : Vertex q) := low v.1.val v.2.val
private theorem tag_project {q} (v : Vertex q) : tagAt (projection v)=tagAt v := by simp [tagAt,projection,low]
private theorem project_le {q} (dvd : 4∣q) (v w : Vertex q) : torusDist (projection v) (projection w)≤torusDist v w := by
  obtain ⟨k,h⟩ := dvd; have a := v.1.isLt; have b := w.1.isLt
  simp only [projection,torusDist]; apply Nat.add_le_add_right
  unfold cyclicGap gap; omega

attribute [local instance] finExistsDec
private def holeMin (i : Fin 3) := if i.val=0 then 1 else 2
private def sameMin (i : Fin 3) := if i.val=0 then 2 else 4

private theorem finiteHole : ∀j r : Fin 4,tagAt (j,r)=0 → ∀i : Fin 3,
    (∀l t : Fin 4,tagAt (l,t)=i.val+1 → holeMin i≤torusDist (j,r) (l,t)) ∧
    ∃l t : Fin 4,tagAt (l,t)=i.val+1 ∧ gap j.val l.val+rowDist r t=holeMin i := by native_decide
private theorem finiteClass : ∀i : Fin 3,
    (∀j r l t : Fin 4,(j,r)≠(l,t) → tagAt (j,r)=i.val+1 → tagAt (l,t)=i.val+1 → sameMin i≤torusDist (j,r) (l,t)) ∧
    ∃j r l t : Fin 4,(j,r)≠(l,t) ∧ tagAt (j,r)=i.val+1 ∧ tagAt (l,t)=i.val+1 ∧ gap j.val l.val+rowDist r t=sameMin i := by native_decide

/-- The distances from any hole to the three prescribed classes are 1, 2, 2. -/
theorem hole_distances {q} (dvd : 4∣q) (v : Vertex q) (hz : tagAt v=0) (i : Fin 3) :
    let n := if i.val=0 then 1 else 2
    (∀w,tagAt w=i.val+1 → n≤torusDist v w) ∧ ∃w,tagAt w=i.val+1 ∧ torusDist v w=n := by
  let a := projection v
  obtain ⟨lb,l,t,hval,hgap⟩ := finiteHole a.1 a.2 ((tag_project v).trans hz) i
  have lower (w : Vertex q) (hw : tagAt w=i.val+1) :=
    Nat.le_trans (lb (projection w).1 (projection w).2 ((tag_project w).trans hw)) (project_le dvd v w)
  obtain ⟨k,hq'⟩ := dvd; have hj := v.1.isLt; have hl := l.isLt
  let w : Vertex q := (⟨4*(v.1.val/4)+l.val,by omega⟩,t)
  have proj : projection w=(l,t) := Prod.ext (Fin.ext (by change (4*(v.1.val/4)+l.val)%4=l.val; omega)) rfl
  have val : tagAt w=i.val+1 := (tag_project w).symm.trans ((congrArg tagAt proj).trans hval)
  have hg : gap v.1.val w.1.val=gap a.1.val l.val := by
    change gap v.1.val (4*(v.1.val/4)+l.val)=gap (v.1.val%4) l.val; unfold gap; omega
  have ub : torusDist v w≤holeMin i := by
    change min (gap v.1.val w.1.val) _+rowDist v.2 t≤_; rw [hg,←hgap]; exact Nat.add_le_add_right (Nat.min_le_left ..) _
  exact ⟨lower,w,val,Nat.le_antisymm ub (lower _ val)⟩

/-- The least separation within each of the first three classes is 2, 4, 4. -/
theorem class_distances {q} (hq : 12≤q) (dvd : 4∣q) (i : Fin 3) :
    let n := if i.val=0 then 2 else 4
    (∀u v : Vertex q,u≠v → tagAt u=i.val+1 → tagAt v=i.val+1 → n≤torusDist u v) ∧
    ∃u v : Vertex q,u≠v ∧ tagAt u=i.val+1 ∧ tagAt v=i.val+1 ∧ torusDist u v=n := by
  obtain ⟨lb,j,r,l,t,ne,a,b,d⟩ := finiteClass i
  have lower (u v : Vertex q) (diff : u≠v) (hu : tagAt u=i.val+1) (hv : tagAt v=i.val+1) : sameMin i≤torusDist u v := by
    by_cases same : projection u=projection v
    · have ce := congrArg (fun p : Vertex 4 => p.1.val) same; change u.1.val%4=v.1.val%4 at ce
      have rows : u.2=v.2 := congrArg (fun p : Vertex 4 => p.2) same
      have neq : u.1.val≠v.1.val := fun eq => diff (Prod.ext (Fin.ext eq) rows)
      obtain ⟨k,eq⟩ := dvd; have cu := u.1.isLt; have cv := v.1.isLt
      have four : 4≤cyclicGap q u.1.val v.1.val := by unfold cyclicGap gap; omega
      unfold sameMin torusDist; split <;> omega
    · exact Nat.le_trans (lb _ _ _ _ same ((tag_project u).trans hu) ((tag_project v).trans hv)) (project_le dvd u v)
  let up (p : Vertex 4) : Vertex q := (⟨p.1.val,by have := p.1.isLt; omega⟩,p.2)
  refine ⟨lower,up (j,r),up (l,t),fun eq => ne (Prod.ext (Fin.ext (congrArg (fun x : Vertex q => x.1.val) eq))
    (congrArg (fun x : Vertex q => x.2) eq)),a,b,?_⟩
  have hj := j.isLt; have hl := l.isLt
  have col : cyclicGap q j.val l.val=gap j.val l.val := by unfold cyclicGap gap; omega
  change cyclicGap q j.val l.val+rowDist r t=_; rwa [col]

end FourRow.Paper
