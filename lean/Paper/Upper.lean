import Paper.Seam
import Paper.BlockData
import Recheck.FiniteUpper

namespace FourRow.Paper

/-- The column digits are read from the top row to the bottom row in base 16. -/
def layout (cols : Array Nat) : Layout := fun j r =>
  ((cols[j]?.getD 0) / 16^(3-r.val))%16

def Checked (q k : Nat) (a : Layout) : Prop :=
  (∀ (j : Fin q) (r : Fin 4), 1 ≤ a j.val r ∧ a j.val r ≤ k) ∧
  ∀ (j : Fin q) (r : Fin 4) (l : Fin q) (s : Fin 4),
    (j,r) ≠ (l,s) → a j.val r = a l.val s → a j.val r < torusDist (j,r) (l,s)

instance (q k : Nat) (a : Layout) : Decidable (Checked q k a) := by
  unfold Checked; infer_instance

theorem checked_valid {q k : Nat} {a : Layout} (h : Checked q k a) : Valid q k a :=
  ⟨fun ⟨j,r⟩ => h.1 j r, fun ⟨j,r⟩ ⟨l,s⟩ hn he _ p =>
    Nat.lt_of_lt_of_le (h.2 j r l s hn he) (torus_metric_le_walk p)⟩

def tailValue (q : Nat) := if q%2 = 1 then 11 else if q%16 = 0 then 9 else 10
def paperValue (q : Nat) := if q ≤ 30 then tableBound q else tailValue q

private def blockTests (b : BlockEntry) : Prop :=
  0 < b.width ∧ b.maxColor ≤ b.width ∧ b.maxColor ≤ 16 ∧
  Checked b.width b.maxColor (layout b.base) ∧ Checked 16 b.maxColor (layout b.pad) ∧
  Checked (b.width+16) b.maxColor (join b.width (layout b.base) (layout b.pad)) ∧
  Checked (16+16) b.maxColor (join 16 (layout b.pad) (layout b.pad))

private instance (b : BlockEntry) : Decidable (blockTests b) := by unfold blockTests; infer_instance

private theorem tested : ∀ i : Fin blockEntries.size, blockTests blockEntries[i] := by native_decide

theorem seed_family (i : Fin blockEntries.size) (t : Nat) :
    let b := blockEntries[i]
    Admits (b.width+t*16) b.maxColor := by
  let b := blockEntries[i]
  obtain ⟨wb,kb,kp,hB,hP,hBP,hPP⟩ := tested i
  exact ⟨_, seam _ _ wb (by decide) kb kp (checked_valid hB) (checked_valid hP)
    (checked_valid hBP) (checked_valid hPP) t⟩

private theorem residue_covered : ∀ r : Fin 16, ∃ i : Fin blockEntries.size,
    blockEntries[i].width % 16 = r.val ∧ blockEntries[i].width ≤ 54 ∧
    blockEntries[i].maxColor ≤ tailValue r.val := by
  have h : ∀ r : Fin 16, (List.finRange blockEntries.size).any (fun i => decide
      (blockEntries[i].width % 16 = r.val ∧ blockEntries[i].width ≤ 54 ∧
        blockEntries[i].maxColor ≤ tailValue r.val)) = true := by native_decide
  intro r
  obtain ⟨i, _, hi⟩ := List.any_eq_true.mp (h r)
  exact ⟨i, of_decide_eq_true hi⟩

private theorem short_range : ∀ i : Fin 24, Checked (i.val+31) (tailValue (i.val+31))
    (layout (shortBlocks[i.val]?.getD #[])) := by native_decide

theorem admits_mono {q k l : Nat} (h : Admits q k) (hk : k ≤ l) : Admits q l := by
  obtain ⟨c,hc⟩ := h; exact ⟨c,hc.mono hk⟩

theorem eventual_upper {q : Nat} (hq : 31 ≤ q) : Admits q (tailValue q) := by
  by_cases hs : q ≤ 54
  · have h := checked_valid (short_range ⟨q-31,by omega⟩)
    change Valid (q-31+31) (tailValue (q-31+31)) _ at h
    rw [show q-31+31=q by omega] at h
    exact ⟨_,h⟩
  · let r : Fin 16 := ⟨q%16,by omega⟩
    obtain ⟨i,hr,hb,hk⟩ := residue_covered r
    let b := blockEntries[i]
    change b.width%16 = q%16 at hr
    change b.width ≤ 54 at hb
    have hq' : b.width+(q/16-b.width/16)*16 = q := by omega
    have ok := seed_family i (q/16-b.width/16)
    change Admits (b.width+(q/16-b.width/16)*16) b.maxColor at ok
    rw [hq'] at ok
    apply admits_mono ok
    have ht : tailValue r.val = tailValue q := by
      unfold tailValue; change (if q%16%2=1 then 11 else if q%16%16=0 then 9 else 10) = _
      rw [show q%16%2 = q%2 by omega, Nat.mod_mod]
    exact ht ▸ hk

theorem all_upper {q : Nat} (hq : 3 ≤ q) : Admits q (paperValue q) := by
  unfold paperValue
  split
  · exact finite_table_upper hq (by assumption)
  · exact eventual_upper (by omega)

end FourRow.Paper
