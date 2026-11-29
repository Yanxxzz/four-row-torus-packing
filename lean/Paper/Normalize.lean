import Paper.Symmetry
import Paper.Marks

namespace FourRow.Paper

def view {q} (hq : 0<q) (c : Vertex q→Nat) := sample (stream hq c) 0 q
def firstOnly {q : Nat} (w : List Nat) (v : Vertex q) : Nat :=
  if (w[v.1.val]?.getD 0).testBit v.2.val then 1 else 2

def maskRank (m : Nat) := if m=5 then 0 else if m=10 then 1 else 2+m
def orderKey (w : List Nat) := w.foldl (fun a m => 16*a+maskRank m) 0

theorem view_first {q} (hq : 0<q) (c : Vertex q→Nat) (v : Vertex q) :
    (firstOnly (view hq c) v==1) = (c v==1) := by
  unfold firstOnly view
  rw [sample_get _ _ _ _ v.1.isLt]
  simp only [Option.getD_some,Nat.zero_add,stream_bit,periodic,Nat.mod_eq_of_lt v.1.isLt]
  by_cases b : c v=1 <;> simpa [b]

theorem view_congr {q} (hq : 0<q) {c f : Vertex q→Nat}
    (h : ∀v, (c v==1)=(f v==1)) : view hq c=view hq f := by
  have s : stream hq c=stream hq f := by
    funext j; unfold stream maskAt flatWindow periodic; simp only [h]
  unfold view; rw [s]

def canonicalWord (q : Nat) (w : List Nat) :=
  if hq : 0<q then
    (List.finRange q).all (fun j => (List.finRange 4).all (fun r =>
      [false,true].all (fun cx => [false,true].all (fun rx =>
        decide (orderKey w ≤ orderKey (view hq
          (fun v => firstOnly w (moved v (j,r) cx rx)))))))) else false

theorem minimal_coloring {q k} (hq : 0<q) (hk : 1≤k) (adm : Admits q k) :
    ∃c, GraphPackingK k (torusEdge q) c ∧ (∀v,Dominated c v) ∧ canonicalWord q (view hq c) := by
  let P := fun n => ∃c : Vertex q→Nat, GraphPackingK k (torusEdge q) c ∧
    (∀v,Dominated c v) ∧ orderKey (view hq c)=n
  obtain ⟨b,hb⟩ := adm
  obtain ⟨d,hd,_,dd⟩ := maximal_first hb hk
  obtain ⟨n,⟨c,hc,dc,eq⟩,least⟩ := least_witness P (n := orderKey (view hq d)) ⟨d,hd,dd,rfl⟩
  refine ⟨c,hc,dc,?_⟩
  simp only [canonicalWord,dif_pos hq,List.all_eq_true,decide_eq_true_eq]
  intro j _ r _ cx _ rx _
  let t : Vertex q := (j,r)
  let cm := fun v => c (moved v t cx rx)
  have ok : P (orderKey (view hq cm)) := ⟨cm,packed_image hc t cx rx,dominated_image dc t cx rx,rfl⟩
  have same := view_congr hq (c := fun v => firstOnly (view hq c) (moved v t cx rx))
    (f := cm) (fun _ => view_first ..)
  rw [same,eq]; exact least _ ok

end FourRow.Paper
