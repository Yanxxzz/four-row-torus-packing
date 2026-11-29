import Paper.Finite
import Paper.NineData

namespace FourRow.Paper.Anchor

def mark9 (v : Nat) := v/4%8=0 ∧ v%4=v/4/8%2*2
instance (v : Nat) : Decidable (mark9 v) := by unfold mark9; infer_instance

def key (v i : Nat) := 16*v+i
def middle (v : Nat) := decide (64≤v ∧ v<128)

def bans (u i : Nat) : List Nat→Nat
  | [] => 0
  | v::xs => if u<v ∧ linearDist u v≤i then 2^(key v i) ||| bans u i xs else bans u i xs

structure Move where
  label : Nat
  bit : Nat
  blocked : Nat

def mkMove (v i : Nat) : Move := ⟨i,key v i,bans v i (List.range 192)⟩
def options (v : Nat) := (if mark9 v then [9] else [1,2,3,4,5,6,7,8]).map (mkMove v)

def accept (winning : List (List Nat)) : List (Bool × List Move) → Nat → List Nat → Bool
  | [], _, seen => winning.contains seen
  | (isMid,opts)::steps, mask, seen => opts.all fun op => mask.testBit op.bit ||
      accept winning steps (mask ||| op.blocked) (if isMid then op.label::seen else seen)

def plan (xs : List Nat) := xs.map (fun v => (middle v,options v))

theorem future_safe {c : Nat→Nat} (pack : OnSites linearDist c (List.range 192) 1 9)
    {u v : Nat} (hu : u<192) (hv : v<192) (xs : List Nat) :
    (bans u (c u) xs).testBit (key v (c v))=false := by
  have bu := pack.palette u (List.mem_range.mpr hu)
  have bv := pack.palette v (List.mem_range.mpr hv)
  induction xs with
  | nil => simp [bans]
  | cons w ws ih =>
    simp only [bans]; split
    next h =>
      have ne : key w (c u) ≠ key v (c v) := by
        intro eq
        unfold key at eq
        have ev : w=v := by omega
        have ec : c u=c v := by omega
        subst w
        have b := ordered_sites pack h.1 hv ec; omega
      simp [Nat.testBit_or,Nat.testBit_two_pow,ne,ih]
    next => exact ih

theorem accepts_actual {c : Nat→Nat} (pack : OnSites linearDist c (List.range 192) 1 9)
    (marks : ∀v,v<192 → (c v=9 ↔ mark9 v)) (winning : List (List Nat))
    (xs : List Nat) (mask : Nat) (seen : List Nat) (hx : ∀v∈xs,v<192)
    (safe : ∀v,v<192 → mask.testBit (key v (c v))=false) (result : accept winning (plan xs) mask seen) :
    ((xs.filter middle).map c).reverse++seen ∈ winning := by
  induction xs generalizing mask seen with
  | nil => simpa [plan,accept,List.contains_iff_mem] using result
  | cons v vs ih =>
    have bound := hx v (by simp)
    have pal := pack.palette v (List.mem_range.mpr bound)
    have mv : mkMove v (c v) ∈ options v := by
      apply List.mem_map.mpr; refine ⟨c v,?_,rfl⟩
      by_cases hit : mark9 v
      · simp [hit,(marks _ bound).mpr hit]
      · have miss : c v≠9 := fun h => hit ((marks _ bound).mp h)
        simp [hit]; omega
    have next := List.all_eq_true.mp result (mkMove v (c v)) mv
    simp only [mkMove,safe v bound,Bool.false_or] at next
    have tail := ih _ _ (fun x hx' => hx x (by simp [hx'])) (fun x h => by
      simp [Nat.testBit_or,safe x h,future_safe pack bound h]) next
    by_cases mb : middle v <;> simpa [mb,List.append_assoc] using tail

def winning := blocks9.toList.map List.reverse
def test := accept winning (plan (List.range 192)) 0 []

private theorem middle_index : (List.range 192).filter middle = (List.range 64).map (64+·) := by decide

theorem codes_of_test (ht : test) {c : Nat→Nat} (pack : OnSites linearDist c (List.range 192) 1 9)
    (marks : ∀v,v<192 → (c v=9 ↔ mark9 v)) :
    (List.range 64).map (fun i => c (64+i)) ∈ blocks9.toList := by
  have val := accepts_actual pack marks winning (List.range 192) 0 [] (fun _ => List.mem_range.mp)
    (by simp) ht
  rw [middle_index,List.map_map,List.append_nil] at val
  obtain ⟨w,hw,eq⟩ := List.mem_map.mp val
  have back := congrArg List.reverse eq
  simp at back
  exact back ▸ hw

end FourRow.Paper.Anchor
