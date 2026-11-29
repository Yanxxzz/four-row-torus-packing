import Paper.Finite

namespace FourRow.Paper

def Dominated {q : Nat} (c : Vertex q → Nat) (v : Vertex q) :=
  ∃ w, c w=1 ∧ torusDist v w ≤ 1

private theorem add_one {q k : Nat} {c : Vertex q → Nat} (hc : GraphPackingK k (torusEdge q) c)
    (hk : 1≤k) (v : Vertex q) (he : ¬Dominated c v) :
    GraphPackingK k (torusEdge q) (fun w => if w=v then 1 else c w) := by
  constructor
  · intro w; by_cases hw : w=v
    · simp [hw,hk]
    · simpa [hw] using hc.1 w
  · intro u w ne eq n walk
    have le := torus_metric_le_walk walk
    by_cases uv : u=v
    · have wv : w≠v := by intro h; exact ne (uv.trans h.symm)
      simp [uv,wv] at eq ⊢
      have sep : 1<torusDist v w := Nat.lt_of_not_ge fun d => he ⟨w,eq.symm,d⟩
      subst u; omega
    · by_cases wv : w=v
      · simp [uv,wv] at eq ⊢
        have sep : 1<torusDist v u := Nat.lt_of_not_ge fun d => he ⟨u,eq,d⟩
        subst w; rw [torus_comm] at sep; omega
      · simpa [uv,wv] using hc.2 u w ne (by simpa [uv,wv] using eq) n walk

/-- The first color can be extended to a dominating independent set on the finite
    torus. Every vertex already colored one keeps its label. -/
theorem maximal_first {q k : Nat} {c : Vertex q → Nat} (hc : GraphPackingK k (torusEdge q) c)
    (hk : 1≤k) : ∃ b, GraphPackingK k (torusEdge q) b ∧ (∀ v, c v=1 → b v=1) ∧
      ∀ v, Dominated b v := by
  classical
  have step (vs : List (Vertex q)) : ∀ c : Vertex q → Nat, GraphPackingK k (torusEdge q) c →
      ∃ b, GraphPackingK k (torusEdge q) b ∧ (∀ w, c w=1 → b w=1) ∧ ∀ w ∈ vs, Dominated b w := by
    induction vs with
    | nil => intro c h; exact ⟨c,h,fun _ h => h,by simp⟩
    | cons v vs ih =>
      intro a ha
      obtain ⟨b,hb,preserves,dom⟩ := ih a ha
      by_cases h : Dominated b v
      · exact ⟨b,hb,preserves,by simpa using And.intro h dom⟩
      · let f := fun w => if w=v then 1 else b w
        have keeps (w) (hw : b w=1) : f w=1 := by simp [f,hw]
        refine ⟨f,add_one hb hk v h,fun w hw => keeps w (preserves w hw),?_⟩
        intro w hw
        rcases List.mem_cons.mp hw with rfl|ht
        · exact ⟨w,by simp [f],by simp [torusDist,cyclicGap,gap]⟩
        · obtain ⟨u,hu,dist⟩ := dom w ht
          exact ⟨u,keeps u hu,dist⟩
  let vs : List (Vertex q) := (List.finRange q).flatMap (fun j => (List.finRange 4).map (j,·))
  obtain ⟨b,hb,ext,all⟩ := step vs c hc
  refine ⟨b,hb,ext,fun ⟨j,r⟩ => all _ ?_⟩
  exact List.mem_flatMap.mpr ⟨j,List.mem_ofFn.mpr ⟨j,rfl⟩,List.mem_map.mpr ⟨r,List.mem_ofFn.mpr ⟨r,rfl⟩,rfl⟩⟩

def periodic {q : Nat} (hq : 0<q) (c : Vertex q → Nat) (j : Nat) (r : Fin 4) :=
  c (⟨j%q,Nat.mod_lt _ hq⟩,r)
def flatWindow {q : Nat} (hq : 0<q) (c : Vertex q → Nat) (start v : Nat) :=
  periodic hq c (start+v/4) ⟨v%4,by omega⟩

theorem window_sites {q k : Nat} (hq : k<q) {c : Vertex q → Nat}
    (hc : GraphPackingK k (torusEdge q) c) (start len : Nat) :
    OnSites linearDist (flatWindow (by omega) c start) (List.range (4*len)) 1 k := by
  have pos : 0<q := by omega
  let a := periodic pos c
  have ha : Valid q k a := by
    have eq : @ringColor a q = c := by
      funext v; obtain ⟨j,r⟩ := v
      simp [ringColor,a,periodic,Nat.mod_eq_of_lt j.isLt]
    change GraphPackingK k (torusEdge q) (@ringColor a q)
    rw [eq]; exact hc
  constructor
  · intro v _; exact hc.1 _
  · apply List.pairwise_iff_getElem.mpr
    intro u v _ _ lt he
    simp only [List.getElem_range] at he ⊢
    let r : Fin 4 := ⟨u%4,by omega⟩
    let s : Fin 4 := ⟨v%4,by omega⟩
    have hd : 0<v/4-u/4 ∨ r≠s := by
      by_cases h : 0<v/4-u/4
      · exact Or.inl h
      · exact Or.inr fun e => by have e' : u%4=v%4 := congrArg Fin.val e; omega
    have hh : start+u/4+(v/4-u/4)=start+v/4 := by omega
    have e : a ((start+u/4)%q) r = a ((start+u/4+(v/4-u/4))%q) s := by
      simpa [a,periodic,flatWindow,r,s,hh] using he
    have b := lift_linear hq ha (start+u/4) (v/4-u/4) r s hd e
    have hg : gap (u/4) (v/4) = v/4-u/4 := by unfold gap; omega
    simpa [a,periodic,flatWindow,r,s,linearDist,rowDist,hg] using b

end FourRow.Paper
