import Paper.Marks

namespace FourRow.Paper

def permitted : List Nat → Bool
  | [] => true
  | a::xs =>
    masks.contains a &&
    (match xs with | b::_ => decide (allowed a b) | [] => true) &&
    (match xs with | b::z::_ => decide (dominated3 a b z) | _ => true) && permitted xs

structure LegalStream (m : Nat→Nat) : Prop where
  masksAt : ∀j, m j ∈ masks
  adjacent : ∀j, allowed (m j) (m (j+1))
  dominates : ∀j, dominated3 (m j) (m (j+1)) (m (j+2))
  unblocked : ∀j n, blocked (sample m j n)=false

theorem permitted_sample {m} (h : LegalStream m) (j n : Nat) : permitted (sample m j n) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have ht := ih (j+1)
    have p := h.masksAt j
    have a := h.adjacent j
    have b := h.dominates j
    cases n with
    | zero => simpa [sample,permitted,List.contains_iff_mem] using p
    | succ n =>
      cases n with
      | zero => simpa [sample,permitted,List.contains_iff_mem,p,a] using h.masksAt (j+1)
      | succ n =>
        change permitted (m j::_) = true
        simp only [sample,permitted,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at ht ⊢
        exact ⟨⟨⟨p,a⟩,b⟩,ht⟩

/-- Four concentric extensions suffice for all the incompatible pairs of phases. -/
def excludedAfter : Nat → List Nat → Bool
  | 0, w => blocked w
  | n+1, w => blocked w || masks.all (fun a => masks.all (fun b =>
    let next := a::(w++[b])
    !permitted next || excludedAfter n next))

theorem survives {m} (h : LegalStream m) (t j n : Nat) :
    excludedAfter t (sample m (j+t) n)=false := by
  induction t generalizing n with
  | zero => exact h.unblocked _ _
  | succ t ih =>
    apply Bool.eq_false_iff.mpr
    intro he
    simp only [excludedAfter,h.unblocked,Bool.false_or] at he
    let l := j+t
    have ext := List.all_eq_true.mp (List.all_eq_true.mp he (m l) (h.masksAt _))
      (m (l+1+n)) (h.masksAt _)
    have form : sample m l (n+2) = m l :: (sample m (l+1) n ++ [m (l+1+n)]) := by
      change m l :: sample m (l+1) (n+1) = _
      rw [sample_append m (l+1) n 1]; rfl
    change (!permitted (m l :: (sample m (l+1) n ++ [m (l+1+n)])) ||
      excludedAfter t (m l :: (sample m (l+1) n ++ [m (l+1+n)])))=true at ext
    rw [←form,permitted_sample h,ih (n+2)] at ext
    contradiction

def singles : List Nat := [0,1,2,4,8]
def strings (alphabet : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => alphabet.flatMap fun v => (strings alphabet n).map (v::·)

theorem in_strings {alphabet w : List Nat} (h : ∀ v ∈ w, v ∈ alphabet) :
    w ∈ strings alphabet w.length := by
  induction w with
  | nil => simp [strings]
  | cons a w ih =>
    exact List.mem_flatMap.mpr ⟨a,h a (by simp),List.mem_map.mpr
      ⟨w,ih (fun v hv => h v (by simp [hv])),rfl⟩⟩

def badCores (d : Nat) :=
  [5,10].flatMap (fun l => (strings singles (d-1)).map (fun mid =>
    l :: (mid ++ [if d%2=1 then l else 15-l])))

private theorem coresChecked : (List.range 6).all fun t =>
    (badCores (t+1)).all fun w => !permitted w || excludedAfter 4 w := by native_decide

def phase (j m : Nat) := (j+(if m=5 then 0 else 1))%2

theorem adjacent_phase {m} (h : LegalStream m) (j d : Nat) (hj : 4≤j) (hd : 1≤d)
    (hs : d≤6) (l : doubled (m j)) (r : doubled (m (j+d)))
    (mid : ∀ t, 0<t → t<d → ¬doubled (m (j+t))) :
    phase j (m j) = phase (j+d) (m (j+d)) := by
  apply Classical.byContradiction; intro flip
  have right : m (j+d) = if d%2=1 then m j else 15-m j := by
    rcases l with hl|hl <;> rcases r with hr|hr <;> rw [hl,hr] at flip ⊢ <;>
      unfold phase at flip <;> simp at flip <;> split <;> omega
  let inner := sample m (j+1) (d-1)
  have small : ∀ v ∈ inner, v ∈ singles := by
    intro v hv
    obtain ⟨i,hi,ei⟩ := mem_sample.mp hv
    have e : j+1+i=j+(i+1) := by omega
    have hd' := mid (i+1) (by omega) (by omega)
    rw [←e,ei] at hd'
    have hm := h.masksAt (j+1+i)
    rw [ei] at hm; simp [masks] at hm; simp [doubled] at hd'; simp [singles]; omega
  have len : inner.length=d-1 := length_sample ..
  have core : sample m j (d+1) ∈ badCores d := by
    have front : sample m j (d+1) = m j :: (inner++[m (j+d)]) := by
      change m j :: sample m (j+1) d = _
      have e := sample_append m (j+1) (d-1) 1
      rw [show d-1+1=d by omega,show j+1+(d-1)=j+d by omega] at e
      exact congrArg (m j :: ·) e
    rw [front]
    apply List.mem_flatMap.mpr
    refine ⟨m j,?_,List.mem_map.mpr ⟨inner,?_,?_⟩⟩
    · simpa [doubled] using l
    · exact len ▸ in_strings small
    · rw [right]
  have test := List.all_eq_true.mp coresChecked (d-1) (List.mem_range.mpr (by omega))
  rw [show d-1+1=d by omega] at test
  have b := List.all_eq_true.mp test _ core
  rw [permitted_sample h] at b
  have ok := survives h 4 (j-4) (d+1)
  rw [show j-4+4=j by omega] at ok
  simp [ok] at b

end FourRow.Paper
