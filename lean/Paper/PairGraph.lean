import Std

namespace FourRow.Paper.PairGraph

abbrev Letter := Nat×Nat
abbrev Word := List Letter
def ordinary := (List.range' 4 6).flatMap fun a => ((List.range' 4 6).filter (· != a)).map (a,·)
def marked := (List.range' 4 6).flatMap fun a => [(10,a),(a,10)]
def compatible (a b : Letter) (h : Nat) :=
  (a.1 != b.1 || decide (a.1<2*h)) && (a.2 != b.2 || decide (a.2<2*h)) &&
  (a.1 != b.2 || decide (a.1<2*h+2)) && (a.2 != b.1 || decide (a.2<2*h+2))
def fits (b : Letter) : Nat→Word→Bool
  | _,[] => true
  | h,a::w => compatible a b h && fits b (h+1) w
def appendLetter (a : Letter) (w : Word) := (a::w).take 4
def successors (w : Word) := (ordinary.filter (fun a => fits a 1 w)).map (fun a => appendLetter a w)
def ends : Nat→Word→List Word
  | 0,w => [w]
  | t+1,w => (successors w).flatMap (ends t)
def states := ends 4 []
def bridgeWalk : Word→Word→Bool
  | _,[] => true
  | w,a::rest => fits a 1 w && bridgeWalk (appendLetter a w) rest
def bridge (last first : Word) := marked.any (fun m => bridgeWalk last (m::first.reverse))

theorem ordinary_mem {a b : Nat} : (a,b)∈ordinary ↔ 4≤a ∧ a≤9 ∧ 4≤b ∧ b≤9 ∧ a≠b := by
  simp [ordinary,List.mem_flatMap,List.mem_map]; omega
theorem marked_mem {a b : Nat} (e : (a=10 ∧ 4≤b ∧ b≤9) ∨ (b=10 ∧ 4≤a ∧ a≤9)) : (a,b)∈marked := by
  rcases e with ⟨rfl,lo,hi⟩|⟨rfl,lo,hi⟩ <;> unfold marked <;> apply List.mem_flatMap.mpr
  · exact ⟨b,List.mem_range'_1.mpr ⟨by omega,by omega⟩,by simp⟩
  · exact ⟨a,List.mem_range'_1.mpr ⟨by omega,by omega⟩,by simp⟩

theorem oneStep {w : Word} {a : Letter} (hn : a∈ordinary) (h : fits a 1 w) : appendLetter a w∈successors w :=
  List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨hn,h⟩,rfl⟩

theorem ends_add (a b : Nat) (w : Word) : ends (a+b) w=(ends a w).flatMap (ends b) := by
  induction a generalizing w with
  | zero => simp [ends]
  | succ a ih => rw [Nat.succ_add,ends,show ends (a+b)=(fun x => (ends a x).flatMap (ends b)) from funext ih]; simp [ends,List.flatMap_assoc,Function.comp_def]

theorem append_path {a b : Nat} {w u v : Word} (hu : u∈ends a w) (hv : v∈ends b u) : v∈ends (a+b) w := by
  rw [ends_add]; exact List.mem_flatMap.mpr ⟨u,hu,hv⟩

/-- Set inclusion suffices: replacing the first fifteen steps by seven keeps both endpoints. -/
def shortens := states.all fun w => let s := ends 7 w; (ends 15 w).all fun v => s.contains v
def cutsFail := states.all fun w => [5,7,9,13].all fun t => (ends t w).all fun v => !(bridge v w)

end FourRow.Paper.PairGraph
