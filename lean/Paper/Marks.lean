import Paper.Stream
import Paper.ForbiddenData
import Paper.MoreData

namespace FourRow.Paper

def markData := badPatterns ++ morePatterns

abbrev RejectsPatterns := ∀ w gs ss, (w,gs,ss) ∈ markData → ∀ c,
  ¬OnSites linearDist c (holes 0 w) 2 10

/-- A placement records the image of each forbidden hole under a symmetry
    of a rectangular four-row strip. All separation inequalities are checked. -/
def imageSite (width id v : Nat) :=
  let j := v/4
  let r := v%4
  4*(if id/8=0 then j else width-1-j) + ((id%4+(if id/4%2=0 then r else 4-r))%4)

abbrev Mark := Nat × List Nat
def mark (w : List Nat) (id : Nat) : Mark :=
  (w.length,(holes 0 w).map (imageSite w.length id))
def marks : List Mark :=
  markData.flatMap fun p => (List.range 16).map (mark p.1)

def Fits (w : List Nat) (id : Nat) : Prop :=
  let f := imageSite w.length id
  ((holes 0 w).all (fun v => decide (f v < 4*w.length))) ∧
  (holes 0 w).Pairwise (fun u v => f u ≠ f v ∧ linearDist (f u) (f v) ≤ linearDist u v)

instance (w : List Nat) (id : Nat) : Decidable (Fits w id) := by unfold Fits; infer_instance

private theorem fit_checked : markData.all (fun p =>
    (List.range 16).all fun i => decide (Fits p.1 i)) := by native_decide

theorem linear_symm (u v : Nat) : linearDist u v = linearDist v u := by
  unfold linearDist cyclicGap gap; omega

theorem mark_obstructs (hb : RejectsPatterns) {a : Mark} (ha : a ∈ marks)
    {c : Nat→Nat} (h : OnSites linearDist c (List.range (4*a.1)) 1 10)
    (empty : ∀ u ∈ a.2, c u ≠ 1) : False := by
  obtain ⟨⟨w,gs,ss⟩,mem,hh⟩ := List.mem_flatMap.mp ha
  obtain ⟨id,hi,rfl⟩ := List.mem_map.mp hh
  have hf : Fits w id := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp fit_checked _ mem) _ hi)
  obtain ⟨inside,pairs⟩ := hf
  let f := imageSite w.length id
  have bound (v : Nat) (hv : v ∈ holes 0 w) : f v<4*w.length :=
    of_decide_eq_true (List.all_eq_true.mp inside v hv)
  apply hb w gs ss mem (fun v => c (f v))
  constructor
  · intro v hv
    have pp := h.palette (f v) (List.mem_range.mpr (bound _ hv))
    have ne := empty (f v) (List.mem_map.mpr ⟨v,hv,rfl⟩)
    omega
  · apply pairs.imp_of_mem
    intro u v hu hv sep same
    have su := bound u hu; have sv := bound v hv
    change f u≠f v ∧ linearDist (f u) (f v) ≤ linearDist u v at sep
    rcases Nat.lt_or_gt_of_ne sep.1 with ord|ord
    · exact Nat.lt_of_lt_of_le (ordered_sites h ord sv same) sep.2
    · have b := ordered_sites h ord su same.symm
      rw [←same,linear_symm (f v)] at b
      exact Nat.lt_of_lt_of_le b sep.2

def hitsMark (w : List Nat) (a : Mark) :=
  w.length == a.1 && a.2.all (fun v => !((w[v/4]?.getD 0).testBit (v%4)))
def blocked (w : List Nat) := marks.any (hitsMark w)

theorem sample_get (m : Nat→Nat) (j n i : Nat) (hi : i<n) :
    (sample m j n)[i]? = some (m (j+i)) := by
  induction n generalizing j i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [sample]
    | succ i => simpa [sample,show j+1+i=j+(i+1) by omega] using ih (j+1) i (by omega)

/-- A legal periodic coloring cannot contain the non-first-color cells of
    any checked obstruction, even across the cyclic boundary. -/
theorem legal_unblocked (hb : RejectsPatterns) {q : Nat} (hq : 11≤q) {c : Vertex q→Nat}
    (hc : GraphPackingK 10 (torusEdge q) c) (j n : Nat) :
    blocked (sample (stream (by omega) c) j n) = false := by
  apply Bool.eq_false_iff.mpr; intro bad
  obtain ⟨a,hm,fit⟩ := List.any_eq_true.mp bad
  simp only [hitsMark,Bool.and_eq_true,beq_iff_eq,length_sample] at fit
  obtain ⟨hsize,forbidden⟩ := fit
  have pack := window_sites (by omega : 10<q) hc j a.1
  apply mark_obstructs hb hm pack
  intro v hv one
  have bound : v<4*a.1 := by
    obtain ⟨p,hp,hh⟩ := List.mem_flatMap.mp hm
    obtain ⟨id,hi,rfl⟩ := List.mem_map.mp hh
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    have f : Fits p.1 id := of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp fit_checked _ hp) _ hi)
    exact of_decide_eq_true (List.all_eq_true.mp f.1 _ hx)
  have e := List.all_eq_true.mp forbidden v hv
  rw [sample_get _ _ _ _ (by omega)] at e
  change (!(stream _ c (j+v/4)).testBit (v%4))=true at e
  have r : v%4<4 := by omega
  have bit := stream_bit (by omega : 0<q) c (j+v/4) ⟨v%4,r⟩
  change periodic _ c (j+v/4) ⟨v%4,r⟩=1 at one
  simp [bit,one] at e

end FourRow.Paper
