import Paper.Local

namespace FourRow.Paper

abbrev Distance := Nat → Nat → Nat

/-- A finite restriction of a coloring; indices need not be consecutive. -/
structure OnSites (d : Distance) (c : Nat → Nat) (xs : List Nat) (lo hi : Nat) : Prop where
  palette : ∀ v ∈ xs, lo ≤ c v ∧ c v ≤ hi
  pairs : xs.Pairwise (fun u v => c u = c v → c u < d u v)

def flatDist (q : Nat) (u v : Nat) : Nat :=
  cyclicGap q (u/4) (v/4) + cyclicGap 4 (u%4) (v%4)

def linearDist (u v : Nat) : Nat :=
  gap (u/4) (v/4) + cyclicGap 4 (u%4) (v%4)

theorem torus_sites {q k : Nat} (hq : 0 < q) (h : Admits q k) :
    ∃ c, OnSites (flatDist q) c (List.range (4*q)) 1 k := by
  obtain ⟨a,ha⟩ := h
  let vertex (v : Nat) : Vertex q :=
    (⟨v/4%q,Nat.mod_lt _ hq⟩,⟨v%4,by omega⟩)
  refine ⟨fun v => a (vertex v), fun v _ => ha.1 _, ?_⟩
  apply List.Pairwise.imp_of_mem _ List.nodup_range
  intro u v hu hv hn he
  have bu := List.mem_range.mp hu
  have bv := List.mem_range.mp hv
  have eu := Nat.mod_eq_of_lt (show u/4<q by omega)
  have ev := Nat.mod_eq_of_lt (show v/4<q by omega)
  have ne : vertex u ≠ vertex v := by
    intro h'
    have hx := congrArg (fun p : Vertex q => p.1.val) h'
    have hy := congrArg (fun p : Vertex q => p.2.val) h'
    change u/4%q=v/4%q at hx
    change u%4=v%4 at hy
    rw [eu,ev] at hx; omega
  simpa [vertex,torusDist,flatDist,eu,ev] using metricK ha _ _ ne he

/-- Try the least member of a prospective set, then its remaining members. -/
def pickHead (ok : Nat → Nat → Bool) (remaining : Nat) (cont : List Nat → Bool) :
    List Nat → Bool
  | [] => false
  | v :: vs => if vs.length < remaining then false else
      cont (vs.filter (ok v)) || pickHead ok remaining cont vs

def canPick (ok : Nat → Nat → Bool) : Nat → List Nat → Bool
  | 0, _ => true
  | n+1, xs => pickHead ok n (canPick ok n) xs

theorem canPick_of_count (ok : Nat → Nat → Bool) (p : Nat → Bool) (n : Nat) (xs : List Nat)
    (h : xs.Pairwise fun u v => p u → p v → ok u v)
    (hn : n ≤ xs.countP p) : canPick ok n xs = true := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    change pickHead ok n (canPick ok n) xs = true
    induction xs with
    | nil => simp at hn
    | cons v vs tail =>
      obtain ⟨hv,hvs⟩ := List.pairwise_cons.mp h
      have len := List.countP_le_length (p := p) (l := vs)
      rw [List.countP_cons] at hn
      simp only [pickHead, if_neg (show ¬vs.length < n by split at hn <;> omega),
        Bool.or_eq_true]
      by_cases hp : p v
      · left
        apply ih _ (hvs.filter _)
        rw [List.countP_filter]
        have eq : vs.countP (fun w => p w && ok v w) = vs.countP p :=
          List.countP_congr fun w hw => by
            simp only [Bool.and_eq_true]; exact ⟨And.left,fun pw => ⟨pw,hv w hw hp pw⟩⟩
        rw [eq]; simp [hp] at hn; omega
      · right; apply tail hvs; simpa [hp] using hn

def atMost (d : Distance) (i b : Nat) (xs : List Nat) : Bool :=
  !canPick (fun u v => decide (i < d u v)) (b+1) xs

theorem atMost_sound {d : Distance} {i b : Nat} {xs : List Nat} {c : Nat → Nat}
    (h : xs.Pairwise (fun u v => c u = c v → c u < d u v)) (ok : atMost d i b xs) :
    xs.countP (fun u => c u == i) ≤ b := by
  apply Nat.le_of_not_gt
  intro h'
  have picked := canPick_of_count (fun u v => decide (i < d u v)) (fun u => c u == i)
    (b+1) xs (h.imp (by
      intro u v h uv vv
      have h1 : c u = i := beq_iff_eq.mp uv
      have h2 : c v = i := beq_iff_eq.mp vv
      exact decide_eq_true (h1 ▸ h (h1.trans h2.symm)))) (by omega)
  simp [atMost,picked] at ok

/-- Sum the occupancies of a consecutive range of labels. -/
def counts (c : Nat → Nat) (xs : List Nat) (lo : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => xs.countP (fun v => c v == lo+n) + counts c xs lo n

theorem counts_cons (c : Nat → Nat) (xs : List Nat) (v lo n : Nat) :
    counts c (v::xs) lo n = counts c xs lo n + (if lo ≤ c v ∧ c v < lo+n then 1 else 0) := by
  induction n with
  | zero => simp [counts, show ¬(lo ≤ c v ∧ c v < lo) by omega]
  | succ n ih =>
    simp only [counts,List.countP_cons,ih,beq_iff_eq]
    by_cases a : c v = lo+n <;> by_cases b : lo ≤ c v ∧ c v < lo+n <;>
      by_cases e : lo ≤ c v ∧ c v < lo+(n+1) <;> simp [a,b,e] <;> omega

theorem counts_all (c : Nat → Nat) (xs : List Nat) (lo n : Nat)
    (h : ∀ v ∈ xs, lo ≤ c v ∧ c v < lo+n) : counts c xs lo n = xs.length := by
  induction xs with
  | nil => induction n <;> simp_all [counts]
  | cons v vs ih =>
    rw [counts_cons, if_pos (h v (by simp)), ih (fun w hw => h w (by simp [hw]))]
    simp

end FourRow.Paper
