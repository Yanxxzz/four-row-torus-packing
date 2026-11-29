import Paper.Phase

namespace FourRow.Paper

def gapCores (d : Nat) : List (List Nat) :=
  [5,10].flatMap fun l => [5,10].flatMap fun r =>
    (strings singles (d-1)).map (fun mid => l::(mid++[r]))

private theorem gapsChecked : (List.range 5).all fun t =>
    (gapCores (t+2)).all fun w => !permitted w || excludedAfter 4 w := by native_decide

theorem no_long_gap {m} (h : LegalStream m) (j d : Nat) (hj : 4≤j)
    (lo : 2≤d) (hi : d≤6) (l : doubled (m j)) (r : doubled (m (j+d)))
    (mid : ∀ t, 0<t → t<d → ¬doubled (m (j+t))) : False := by
  let inner := sample m (j+1) (d-1)
  have small : ∀ v ∈ inner, v ∈ singles := by
    intro v hv; obtain ⟨i,ii,ei⟩ := mem_sample.mp hv
    have nd := mid (i+1) (by omega) (by omega)
    rw [show j+(i+1)=j+1+i by omega,ei] at nd
    have hm := h.masksAt (j+1+i); rw [ei] at hm
    simp [masks] at hm; simp [doubled] at nd; simp [singles]; omega
  have len : inner.length=d-1 := length_sample ..
  have shape : sample m j (d+1) = m j::(inner++[m (j+d)]) := by
    have e := sample_append m (j+1) (d-1) 1
    rw [show d-1+1=d by omega,show j+1+(d-1)=j+d by omega] at e
    exact congrArg (m j :: ·) e
  have core : sample m j (d+1) ∈ gapCores d := by
    rw [shape]
    exact List.mem_flatMap.mpr ⟨m j,by simpa [doubled] using l,
      List.mem_flatMap.mpr ⟨m (j+d),by simpa [doubled] using r,
        List.mem_map.mpr ⟨inner,len ▸ in_strings small,rfl⟩⟩⟩
  have test := List.all_eq_true.mp gapsChecked (d-2) (List.mem_range.mpr (by omega))
  rw [show d-2+2=d by omega] at test
  have b := List.all_eq_true.mp test _ core
  have ok := survives h 4 (j-4) (d+1)
  rw [show j-4+4=j by omega] at ok
  simp [permitted_sample h,ok] at b

theorem next_double {m : Nat→Nat} (legal : LegalStream m) (j : Nat) (hj : 4≤j)
    (left : doubled (m j)) (dense : ∀a, ∃ i, i<6 ∧ doubled (m (a+i))) : doubled (m (j+1)) := by
  have first (d : Nat) (lo : 1≤d) (hi : d≤6) (right : doubled (m (j+d))) : doubled (m (j+1)) := by
    induction d using Nat.strongRecOn with
    | ind d ih =>
      by_cases one : d=1
      · simpa [one] using right
      · by_cases mid : ∃t, 0<t ∧ t<d ∧ doubled (m (j+t))
        · obtain ⟨t,ht,sm,hm⟩ := mid; exact ih t sm (by omega) (by omega) hm
        · exact False.elim (no_long_gap legal j d hj (by omega) hi left right
            (fun t a b h => mid ⟨t,a,b,h⟩))
  obtain ⟨i,hi,double⟩ := dense (j+1)
  exact first (i+1) (by omega) (by omega) (by rwa [show j+(i+1)=j+1+i by omega])

def checker (b j : Nat) := if j%2=0 then b else 15-b

/-- On a maximal first class, even ten colors force an alternating checkerboard. -/
theorem checker_stream (cert : RejectsPatterns) {q : Nat} (hq : 11≤q) {b : Vertex q→Nat}
    (hb : GraphPackingK 10 (torusEdge q) b) (dom : ∀v, Dominated b v) :
    ∃ a, doubled a ∧ ∀j, stream (by omega) b j=checker a j := by
  let m := stream (by omega : 0<q) b
  have H (j : Nat) := linear_masks (window_sites (by omega : 10<q) hb j 2)
  have legal : LegalStream m := {
    masksAt := fun j => by simpa [m,shift_mask] using (H j).1 0 (by decide)
    adjacent := fun j => by simpa [m,shift_mask] using (H j).2 0 (by decide)
    dominates := stream_dominated (by omega) dom
    unblocked := legal_unblocked cert hq hb }
  have dense (j : Nat) : ∃ i, i<6 ∧ doubled (m (j+i)) := by
    obtain ⟨v,hv,dv⟩ := six_column_double_on_torus hq hb j
    rw [word_stream,Nat.add_zero] at hv
    obtain ⟨i,hi,e⟩ := mem_sample.mp hv
    exact ⟨i,hi,by change doubled (stream _ b (j+i)); rwa [e]⟩
  obtain ⟨i,hi,hd⟩ := dense 4
  have always (n : Nat) : doubled (m (4+i+n)) := by
    induction n with
    | zero => simpa using hd
    | succ n ih => exact next_double legal (4+i+n) (by omega) ih dense
  have doubles (j : Nat) : doubled (m j) := by
    have hd' := always (j+q-(4+i))
    rw [show 4+i+(j+q-(4+i))=j+q by omega] at hd'
    change doubled (stream _ b (j+q)) at hd'; rwa [stream_period] at hd'
  have step (j : Nat) : m (j+1)=15-m j := by
    have a := legal.adjacent j
    rcases doubles j with h|h <;> rcases doubles (j+1) with t|t <;> rw [h,t] at a ⊢ <;>
      first | decide | exact False.elim ((by decide : ¬allowed 5 5) a) |
        exact False.elim ((by decide : ¬allowed 10 10) a)
  refine ⟨m 0,doubles 0,?_⟩; intro j
  change m j=checker (m 0) j
  have le : m 0≤15 := by rcases doubles 0 with h|h <;> omega
  induction j with
  | zero => simp [checker]
  | succ j ih =>
    rw [step,ih]; unfold checker
    by_cases even : j%2=0 <;> by_cases e : (j+1)%2=0 <;> simp [even,e] <;> omega

end FourRow.Paper
