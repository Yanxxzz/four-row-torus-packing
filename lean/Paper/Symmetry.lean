import Paper.Stream

namespace FourRow.Paper

def turn {n} (x t : Fin n) : Fin n :=
  ⟨(x.val+t.val)%n,Nat.mod_lt _ (by have := x.isLt; omega)⟩
def flip {n} (x : Fin n) (rev : Bool) : Fin n :=
  if rev then ⟨n-1-x.val,by have := x.isLt; omega⟩ else x
def axis {n} (x t : Fin n) (rev : Bool) := turn (flip x rev) t

theorem circular_turn {n : Nat} (x y t : Fin n) :
    cyclicGap n (turn x t).val (turn y t).val = cyclicGap n x.val y.val := by
  have hx := x.isLt; have hy := y.isLt; have ht := t.isLt
  have form (a : Fin n) : (turn a t).val = if a.val+t.val<n then a.val+t.val else a.val+t.val-n := by
    change (a.val+t.val)%n = _
    split
    · exact Nat.mod_eq_of_lt (by assumption)
    · rw [Nat.mod_eq_sub_mod (by omega : n≤a.val+t.val),
          Nat.mod_eq_of_lt (by have := a.isLt; omega)]
  rw [form,form]; unfold cyclicGap gap; split <;> split <;> omega

theorem circular_axis {n : Nat} (x y t : Fin n) (rev : Bool) :
    cyclicGap n (axis x t rev).val (axis y t rev).val = cyclicGap n x.val y.val := by
  rw [axis,axis,circular_turn]
  cases rev with
  | false => rfl
  | true =>
    have hx := x.isLt; have hy := y.isLt
    change cyclicGap n (n-1-x.val) (n-1-y.val) = _
    unfold cyclicGap gap; omega

theorem axis_onto {n : Nat} (t y : Fin n) (rev : Bool) : ∃x, axis x t rev = y := by
  have ht := t.isLt; have hy := y.isLt
  let a : Fin n := ⟨(y.val+n-t.val)%n,Nat.mod_lt _ (by omega)⟩
  have front : turn a t=y := by
    apply Fin.ext
    change (((y.val+n-t.val)%n+t.val)%n)=y.val
    rw [Nat.mod_add_mod,show y.val+n-t.val+t.val=y.val+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hy]
  cases rev with
  | false => exact ⟨a,front⟩
  | true =>
    refine ⟨flip a true,?_⟩
    have double : flip (flip a true) true=a := by apply Fin.ext; change n-1-(n-1-a.val)=_; have := a.isLt; omega
    unfold axis; rw [double]; exact front

def moved {q} (v t : Vertex q) (cx rx : Bool) : Vertex q :=
  (axis v.1 t.1 cx,axis v.2 t.2 rx)

theorem moved_dist {q} (v w t : Vertex q) (cx rx : Bool) :
    torusDist (moved v t cx rx) (moved w t cx rx) = torusDist v w := by
  simp only [torusDist,moved,circular_axis]

theorem moved_inj {q} (t : Vertex q) (cx rx : Bool) {v w : Vertex q}
    (h : moved v t cx rx=moved w t cx rx) : v=w := by
  have dz : torusDist v w=0 := by rw [←moved_dist v w t cx rx,h]; simp [torusDist,cyclicGap,gap]
  change cyclicGap q v.1.val w.1.val+cyclicGap 4 v.2.val w.2.val=0 at dz
  have hv := v.1.isLt; have hw := w.1.isLt; have hr := v.2.isLt; have hs := w.2.isLt
  unfold cyclicGap gap at dz
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem moved_onto {q} (t v : Vertex q) (cx rx : Bool) : ∃w, moved w t cx rx=v := by
  obtain ⟨j,hj⟩ := axis_onto t.1 v.1 cx
  obtain ⟨r,hr⟩ := axis_onto t.2 v.2 rx
  exact ⟨(j,r),Prod.ext hj hr⟩

theorem packed_image {q k} {c : Vertex q→Nat} (h : GraphPackingK k (torusEdge q) c)
    (t : Vertex q) (cx rx : Bool) : GraphPackingK k (torusEdge q) (fun v => c (moved v t cx rx)) := by
  refine ⟨fun _ => h.1 _,?_⟩; intro u v ne eq _ walk
  have sep := metricK h (moved u t cx rx) (moved v t cx rx) (fun e => ne (moved_inj t cx rx e)) eq
  rw [moved_dist] at sep; exact Nat.lt_of_lt_of_le sep (torus_metric_le_walk walk)

theorem dominated_image {q} {c : Vertex q→Nat} (h : ∀v,Dominated c v)
    (t : Vertex q) (cx rx : Bool) : ∀v, Dominated (fun u => c (moved u t cx rx)) v := by
  intro v
  obtain ⟨w,one,bound⟩ := h (moved v t cx rx)
  obtain ⟨u,rfl⟩ := moved_onto t w cx rx
  exact ⟨u,one,by rwa [moved_dist] at bound⟩

theorem least_witness (P : Nat→Prop) {n : Nat} (hn : P n) : ∃b,P b ∧ ∀a,P a → b≤a := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases smaller : ∃a,a<n ∧ P a
    · obtain ⟨a,lt,pa⟩ := smaller; exact ih a lt pa
    · exact ⟨n,hn,fun a pa => Nat.le_of_not_gt fun lt => smaller ⟨a,lt,pa⟩⟩

end FourRow.Paper
