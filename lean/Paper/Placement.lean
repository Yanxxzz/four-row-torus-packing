import Paper.CenterCheck
import Paper.Stream
import Paper.Marks

namespace FourRow.Paper

theorem packing_any {d : Distance} {c : Nat→Nat} {N lo hi : Nat}
    (h : OnSites d c (List.range N) lo hi) (sym : ∀u v,d u v=d v u)
    {u v : Nat} (hu : u<N) (hv : v<N) (ne : u≠v) (eq : c u=c v) : c u<d u v := by
  rcases Nat.lt_or_gt_of_ne ne with lt|lt
  · exact ordered_sites h lt hv eq
  · rw [eq,sym]; exact ordered_sites h lt hu eq.symm

private theorem has_window9 : WindowHasNine := by
  intro c h; obtain ⟨v,ok,_⟩ := twentyColumnWindow c h; exact ⟨v,ok⟩

theorem origin_anchor {q : Nat} (hq : 10≤q) {c : Vertex q→Nat} (hc : GraphPackingK 9 (torusEdge q) c) :
    ∃ t : Fin 8, ∃r : Fin 4, periodic (by omega) c t.val r=9 := by
  obtain ⟨v,mid,nine⟩ := has_window9 _ (liftedWindow_packing hq ((graphPacking_torus_iff _).mp hc) (q-6))
  obtain ⟨lo,hi⟩ := mid
  refine ⟨⟨v.1.val-6,by omega⟩,v.2,?_⟩
  change c (point hq (q-6+v.1.val) v.2)=9 at nine
  rw [show q-6+v.1.val=v.1.val-6+q by omega] at nine
  simpa [point,periodic] using nine

theorem advances {q} (hq : 10≤q) {c : Vertex q→Nat} (hc : GraphPackingK 9 (torusEdge q) c)
    (j : Nat) (r : Fin 4) (nine : periodic (by omega) c j r=9) :
    periodic (by omega) c (j+8) (opposite r)=9 := by
  have h := next_nine has_window9 hq ((graphPacking_torus_iff _).mp hc) (j := j+q) (by omega) r
    (by simpa [point,periodic] using nine)
  rw [show j+q+8=(j+8)+q by omega] at h
  simpa [point,periodic] using h

def isNine (j : Nat) (r : Fin 4) := j%8=0 ∧ r.val=j/8%2*2

/-- Once the origin has label nine, every subsequent occurrence has a fixed
    residue and a fixed row. -/
theorem anchored_pattern {q} (hq : 10≤q) {c : Vertex q→Nat} (hc : GraphPackingK 9 (torusEdge q) c)
    (zero : periodic (by omega) c 0 0=9) (j : Nat) (r : Fin 4) :
    periodic (by omega) c j r=9 ↔ isNine j r := by
  let pos : 0<q := by omega
  let row (n : Nat) : Fin 4 := ⟨(2*n)%4,by omega⟩
  have atN (n : Nat) : periodic pos c (8*n) (row n)=9 := by
    induction n with
    | zero => exact zero
    | succ n ih =>
      have a := advances hq hc (8*n) (row n) ih
      have e : opposite (row n)=row (n+1) := by
        apply Fin.ext; change ((2*n)%4+2)%4=(2*(n+1))%4; omega
      simpa [e,Nat.mul_succ] using a
  let n := j/8
  let h := j%8
  have arith : 8*n+h=j := by dsimp [n,h]; omega
  have fr : (row n).val=j/8%2*2 := by dsimp [row,n]; omega
  constructor
  · intro hit
    by_cases matchPos : 4*h+r.val=(row n).val
    · have lr := r.isLt; have lrow := (row n).isLt
      change j%8=0 ∧ r.val=j/8%2*2
      dsimp [h] at matchPos; omega
    · have hw := window_sites (by omega : 9<q) hc (8*n) 8
      let f := flatWindow pos c (8*n)
      have a : f (row n).val=9 := by
        have v := flat_at pos c (8*n) 0 (row n).val (row n).isLt
        simpa [f] using v.trans (by simpa using atN n)
      have b : f (4*h+r.val)=9 := by
        rw [show f (4*h+r.val)=periodic pos c (8*n+h) r from flat_at pos c (8*n) h r.val r.isLt,arith]; exact hit
      have rh := r.isLt; have rr := (row n).isLt; have hh : h<8 := by dsimp [h]; omega
      have conflict := packing_any hw linear_symm (u := (row n).val) (v := 4*h+r.val)
        (by omega) (by omega) (Ne.symm matchPos) (a.trans b.symm)
      change f _<linearDist _ _ at conflict
      rw [a] at conflict
      have maxRow := row_le_two (row n) r
      unfold linearDist at conflict
      rw [Nat.mod_eq_of_lt rr,show (4*h+r.val)%4=r.val by omega] at conflict
      unfold gap at conflict; omega
  · rintro ⟨hz,hr⟩
    have e : r=row n := Fin.ext (hr.trans fr.symm)
    have jn : j=8*n := by dsimp [n]; omega
    rw [e]; exact jn ▸ atN n

/-- The physical coloring itself, restricted to any normalized complete block,
    belongs to the finite catalog. -/
theorem normalized_block {s : Nat} (hs : 0<s) {c : Vertex (16*s)→Nat}
    (hc : GraphPackingK 9 (torusEdge (16*s)) c)
    (zero : periodic (by omega) c 0 0=9) (t : Nat) :
    (List.range 64).map (flatWindow (by omega) c (16*t)) ∈ blocks9.toList := by
  have pos : 0<16*s := by omega
  let base := 16*t+16*s-16
  have chk := Anchor.center_catalog (window_sites (by omega : 9<16*s) hc base 48) (by
    intro v _
    let r : Fin 4 := ⟨v%4,by omega⟩
    change periodic pos c (base+v/4) r=9 ↔ Anchor.mark9 v
    rw [anchored_pattern (by omega) hc zero]
    unfold isNine Anchor.mark9; change _ ∧ v%4=_ ↔ _
    dsimp [base]; omega)
  have eq (i : Nat) : flatWindow pos c base (64+i)=flatWindow pos c (16*t) i := by
    unfold flatWindow periodic
    have aa : base+(64+i)/4=(16*t+i/4)+16*s := by dsimp [base]; omega
    simp [aa,show (64+i)%4=i%4 by omega]
  simpa only [eq] using chk

end FourRow.Paper
