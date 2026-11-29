import Paper.Capacity

namespace FourRow.Paper

abbrev Limit := Nat × Nat
def occ (c : Nat → Nat) (xs : List Nat) (i : Nat) := xs.countP fun v => c v == i
def total (c : Nat → Nat) (xs : List Nat) (gs : List Limit) :=
  (gs.map fun g => occ c xs g.1).sum
def budget (gs : List Limit) := (gs.map Prod.snd).sum

def tighten (d : Distance) (i : Nat) (xs : List Nat) : Nat → Nat
  | 0 => 0
  | b+1 => if atMost d i b xs then tighten d i xs b else b+1

theorem tighten_sound {d : Distance} {i : Nat} {xs : List Nat} {c : Nat → Nat}
    (h : xs.Pairwise (fun u v => c u = c v → c u < d u v)) (b : Nat) (hb : occ c xs i ≤ b) :
    occ c xs i ≤ tighten d i xs b := by
  induction b with
  | zero => exact hb
  | succ b ih => unfold tighten; split
                 · exact ih (atMost_sound h (by assumption))
                 · exact hb

def narrow (d : Distance) (xs : List Nat) (gs : List Limit) : List Limit :=
  gs.map fun g => (g.1,tighten d g.1 xs g.2)

theorem total_le_narrow {d : Distance} {xs : List Nat} {c : Nat → Nat}
    (h : xs.Pairwise (fun u v => c u = c v → c u < d u v)) (gs : List Limit)
    (hb : ∀ g ∈ gs, occ c xs g.1 ≤ g.2) : total c xs gs ≤ budget (narrow d xs gs) := by
  induction gs with
  | nil => simp [total,budget,narrow]
  | cons g gs ih =>
    have a := tighten_sound h g.2 (hb g (by simp))
    have b := ih (fun u hu => hb u (by simp [hu]))
    simpa [total,budget,narrow] using Nat.add_le_add a b

/-- Enumerate separated subsets of cardinality at least m. An omitted vertex
    stays available to subsequent colors. Fuel bounds the remaining list length. -/
def selectClass (ok : Nat → Nat → Bool) :
    Nat → Nat → List Nat → (List Nat → Bool) → Bool
  | 0, m, _, f => m == 0 && f []
  | _+1, m, [], f => m == 0 && f []
  | fuel+1, m, v::vs, f =>
    if vs.length+1 < m then false else
    selectClass ok fuel (m-1) (vs.filter (ok v)) (fun tail => f (v::tail)) ||
    selectClass ok fuel m vs f

theorem selectClass_complete (ok : Nat → Nat → Bool) (p : Nat → Bool) (fuel : Nat)
    (m : Nat) (xs : List Nat) (f : List Nat → Bool) (hl : xs.length ≤ fuel)
    (h : xs.Pairwise (fun u v => p u → p v → ok u v)) (hm : m ≤ xs.countP p)
    (hf : f (xs.filter p)) : selectClass ok fuel m xs f := by
  induction fuel generalizing m xs f with
  | zero => cases xs <;> simp_all [selectClass]
  | succ fuel ih =>
    cases xs with
    | nil => simp_all [selectClass]
    | cons v vs =>
      obtain ⟨hv,hvs⟩ := List.pairwise_cons.mp h
      have vl : vs.length ≤ fuel := by simpa using hl
      have lim := List.countP_le_length (p := p) (l := v::vs)
      simp only [List.length_cons] at lim
      simp only [selectClass,if_neg (show ¬vs.length+1<m by omega),Bool.or_eq_true]
      by_cases hp : p v
      · left
        have same : (vs.filter (ok v)).filter p = vs.filter p := by
          rw [List.filter_filter]
          apply List.filter_congr
          intro w hw
          by_cases pw : p w <;> simp [pw, show p w → ok v w from hv w hw hp]
        apply ih _ _ _ (Nat.le_trans (List.length_filter_le ..) vl) (hvs.filter _)
        · rw [List.countP_eq_length_filter,same,← List.countP_eq_length_filter]
          simp [hp] at hm; omega
        · simpa [hp,same] using hf
      · right; apply ih _ _ _ vl hvs
        · simpa [hp] using hm
        · simpa [hp] using hf

/-- Delete the members of one chosen set, preserving the original site order. -/
def without (xs chosen : List Nat) := xs.filter fun v => !chosen.contains v

theorem without_class (xs : List Nat) (p : Nat → Bool) :
    without xs (xs.filter p) = xs.filter (fun v => !p v) := by
  apply List.filter_congr
  intro v hv
  simp [List.contains_iff_mem,hv]

theorem length_without (xs : List Nat) (p : Nat → Bool) :
    (xs.filter (fun v => !p v)).length + xs.countP p = xs.length := by
  induction xs with
  | nil => rfl
  | cons v vs ih => by_cases hp : p v <;> simp [hp] <;> omega

theorem total_without (c : Nat → Nat) (xs : List Nat) (i : Nat) (gs : List Limit)
    (h : i ∉ gs.map Prod.fst) :
    total c (xs.filter (fun v => !(c v == i))) gs = total c xs gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have hne : i ≠ g.1 := by simpa using (show i ≠ g.1 by intro e; exact h (by simp [e]))
    have ht : i ∉ gs.map Prod.fst := fun hm => h (by simp [hm])
    change occ _ _ _ + total _ _ _ = occ _ _ _ + total _ _ _
    rw [ih ht]
    congr 1
    unfold occ; rw [List.countP_filter]
    apply List.countP_congr
    intro w _
    simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,beq_eq_false_iff_ne]
    exact ⟨And.left,fun hw => ⟨hw,by intro e; exact hne (e.symm.trans hw)⟩⟩

def coverSearch (d : Distance) (singles : Nat) : List Limit → List Nat → Bool
  | [], xs => xs.length ≤ singles
  | g::gs, xs =>
    let rest := budget (narrow d xs gs)
    let here := tighten d g.1 xs g.2
    if singles+rest+here < xs.length then false else
    selectClass (fun u v => decide (g.1 < d u v)) xs.length
      (xs.length-(singles+rest)) xs (fun chosen => coverSearch d singles gs (without xs chosen))

theorem coverSearch_complete {d : Distance} (single : Nat) (gs : List Limit) (xs : List Nat)
    (c : Nat → Nat) (h : xs.Pairwise (fun u v => c u=c v → c u<d u v))
    (hd : (gs.map Prod.fst).Nodup) (hb : ∀ g ∈ gs, occ c xs g.1 ≤ g.2)
    (hn : xs.length ≤ single+total c xs gs) : coverSearch d single gs xs := by
  induction gs generalizing xs with
  | nil => simpa [coverSearch,total] using hn
  | cons g gs ih =>
    have ha := tighten_sound h g.2 (hb g (by simp))
    have bs := fun u (hu : u ∈ gs) => hb u (by simp [hu])
    have ht := total_le_narrow h gs bs
    change xs.length ≤ single+(occ c xs g.1+total c xs gs) at hn
    simp only [coverSearch,if_neg (show ¬single+budget (narrow d xs gs)+tighten d g.1 xs g.2
        < xs.length by omega)]
    apply selectClass_complete _ (fun v => c v == g.1) _ _ _ _ (by omega)
    · apply h.imp
      intro u v huv cu cv
      have hu := beq_iff_eq.mp cu
      have hv := beq_iff_eq.mp cv
      exact decide_eq_true (hu ▸ huv (hu.trans hv.symm))
    · change _ ≤ occ c xs g.1; omega
    · rw [without_class]
      obtain ⟨notmem,nd⟩ := List.nodup_cons.mp hd
      apply ih _ (h.filter _) nd
      · intro u hu
        exact Nat.le_trans (List.filter_sublist.countP_le) (bs u hu)
      · rw [total_without _ _ _ _ notmem]
        have := length_without xs (fun v => c v == g.1)
        change _ + occ c xs g.1 = _ at this
        omega

end FourRow.Paper
