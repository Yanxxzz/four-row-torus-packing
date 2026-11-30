import Paper.AllNine

namespace FourRow.Paper.SmallCount

/-- Consecutive sites use distinct groups of sixteen bits. -/
def key (u i : Nat) := 16*u+i

def bans (q u i : Nat) : List Nat → Nat
  | [] => 0
  | v::vs => if flatDist q u v ≤ i then 2^(key v i) ||| bans q u i vs else bans q u i vs

structure Move where
  label : Nat
  bit : Nat
  blocked : Nat

def moveFor (q u i : Nat) : Move := ⟨i,key u i,bans q u i (List.range (4*q))⟩
def labels := [1,2,3,4,5,6,7,8,9]
def options (q u : Nat) := labels.map (moveFor q u)
def plan (q : Nat) (sites : List Nat) := sites.map (options q)

def branch (children : Nat → List (List Nat)) (mask : Nat) (m : Move) : List (List Nat) :=
  if mask.testBit m.bit then [] else (children (mask ||| m.blocked)).map (m.label :: ·)

def words : List (List Move) → Nat → List (List Nat)
  | [], _ => [[]]
  | opts::tail, mask => opts.flatMap (branch (words tail) mask)

def count : List (List Move) → Nat → Nat
  | [], _ => 1
  | opts::tail, mask => (opts.map (fun m => if mask.testBit m.bit then 0 else
        count tail (mask ||| m.blocked))).sum

def total (q : Nat) := count (plan q (List.range (4*q))) 0

theorem count_length (rows : List (List Move)) (mask : Nat) :
    (words rows mask).length = count rows mask := by
  induction rows generalizing mask with
  | nil => rfl
  | cons opts tail ih =>
    simp only [words,count,List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro m _
    simp only [branch]
    split <;> simp_all

private theorem branch_mem {children : Nat → List (List Nat)} {mask : Nat} {m : Move} {w : List Nat} :
    w ∈ branch children mask m ↔ mask.testBit m.bit=false ∧
      ∃ z, z ∈ children (mask ||| m.blocked) ∧ w=m.label::z := by
  by_cases h : mask.testBit m.bit
  · simp [branch,h]
  · have off : mask.testBit m.bit=false := by cases hb : mask.testBit m.bit <;> simp_all
    simp only [branch,off,Bool.false_eq_true,if_false,List.mem_map,true_and]
    exact exists_congr fun z => and_congr_right fun _ => eq_comm

theorem word_length {rows : List (List Move)} {mask : Nat} {w : List Nat} (h : w ∈ words rows mask) :
    w.length=rows.length := by
  induction rows generalizing w mask with
  | nil => simpa [words] using h
  | cons opts tail ih =>
    obtain ⟨m,_,hb⟩ := List.mem_flatMap.mp h
    obtain ⟨_,z,hz,rfl⟩ := branch_mem.mp hb
    simp [ih hz]

private theorem no_duplicates (q : Nat) (xs : List Nat) (mask : Nat) :
    (words (plan q xs) mask).Nodup := by
  induction xs generalizing mask with
  | nil => simp [plan,words]
  | cons u us ih =>
    apply List.pairwise_flatMap.mpr
    constructor
    · intro m _
      unfold branch; split
      · exact .nil
      · apply List.pairwise_map.mpr
        exact (ih _).imp (fun h e => h (List.cons.inj e).2)
    · change (labels.map (moveFor q u)).Pairwise _
      apply List.pairwise_map.mpr
      have nd : labels.Nodup := by decide
      apply nd.imp
      intro i j ne x hx y hy eq
      obtain ⟨_,a,_,rfl⟩ := branch_mem.mp hx
      obtain ⟨_,b,_,rfl⟩ := branch_mem.mp hy
      exact ne (List.cons.inj eq).1

theorem bans_spec {q u i v j : Nat} (hi : i<16) (hj : j<16) (xs : List Nat) :
    (bans q u i xs).testBit (key v j)=true ↔ v ∈ xs ∧ i=j ∧ flatDist q u v ≤ i := by
  induction xs with
  | nil => simp [bans]
  | cons a as ih =>
    have eq : key a i=key v j ↔ v=a ∧ i=j := by unfold key; omega
    by_cases d : flatDist q u a≤i
    · simp only [bans,if_pos d,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
        decide_eq_true_eq,ih,List.mem_cons]
      constructor
      · rintro (h|⟨h,e,t⟩)
        · obtain ⟨rfl,rfl⟩ := eq.mp h; exact ⟨Or.inl rfl,rfl,d⟩
        · exact ⟨Or.inr h,e,t⟩
      · rintro ⟨h,e,t⟩; rcases h with rfl|h
        · exact Or.inl (eq.mpr ⟨rfl,e⟩)
        · exact Or.inr ⟨h,e,t⟩
    · simp only [bans,if_neg d,ih,List.mem_cons]
      constructor
      · rintro ⟨h,e,t⟩; exact ⟨Or.inr h,e,t⟩
      · rintro ⟨h,e,t⟩; rcases h with rfl|h
        · exact False.elim (d t)
        · exact ⟨h,e,t⟩

private def Good (q : Nat) (f : Nat → Nat) (xs : List Nat) (mask : Nat) :=
  (∀ v ∈ xs, 1≤f v ∧ f v≤9 ∧ mask.testBit (key v (f v))=false) ∧
  xs.Pairwise (fun u v => f u=f v → f u<flatDist q u v)

private theorem good_cons (q u : Nat) (f : Nat → Nat) (xs : List Nat) (mask : Nat)
    (bounds : ∀ v ∈ xs, v<4*q) :
    Good q f (u::xs) mask ↔
      (1≤f u ∧ f u≤9 ∧ mask.testBit (key u (f u))=false) ∧
      Good q f xs (mask ||| (moveFor q u (f u)).blocked) := by
  simp only [Good,List.forall_mem_cons,List.pairwise_cons,moveFor,Nat.testBit_or,Bool.or_eq_false_iff]
  constructor
  · rintro ⟨⟨p,ps⟩,near,rest⟩
    refine ⟨p,⟨?_,rest⟩⟩
    intro v hv
    obtain ⟨lo,hi,unmarked⟩ := ps v hv
    refine ⟨lo,hi,unmarked,?_⟩
    cases hb : (bans q u (f u) (List.range (4*q))).testBit (key v (f v)) with
    | false => rfl
    | true =>
      obtain ⟨_,eq,close⟩ := (bans_spec (by omega : f u<16) (by omega : f v<16) _).mp hb
      exact False.elim ((Nat.not_lt_of_ge close) (near v hv eq))
  · rintro ⟨p,ps,rest⟩
    refine ⟨⟨p,fun v h => ⟨(ps v h).1,(ps v h).2.1,(ps v h).2.2.1⟩⟩,?_,rest⟩
    intro v hv eq
    by_cases close : flatDist q u v ≤ f u
    · obtain ⟨_,hi,_,hb⟩ := ps v hv
      have conflict := (bans_spec (by omega : f u<16) (by omega : f v<16) _).mpr
        ⟨List.mem_range.mpr (bounds v hv),eq,close⟩
      rw [hb] at conflict; contradiction
    · omega

private theorem mem_codes (q : Nat) (f : Nat→Nat) (xs : List Nat) (mask : Nat)
    (bounds : ∀ v ∈ xs, v<4*q) :
    xs.map f ∈ words (plan q xs) mask ↔ Good q f xs mask := by
  induction xs generalizing mask with
  | nil => simp [plan,words,Good]
  | cons u us ih =>
    have hb (v) (hv : v∈us) := bounds v (List.mem_cons_of_mem u hv)
    rw [good_cons q u f us mask hb]
    change f u::us.map f ∈ (labels.map (moveFor q u)).flatMap _ ↔ _
    have label_range (i : Nat) : i∈labels ↔ 1≤i ∧ i≤9 := by simp [labels]; omega
    constructor
    · intro hu
      obtain ⟨m,hm,branchHit⟩ := List.mem_flatMap.mp hu
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
      obtain ⟨bit,z,hz,e⟩ := branch_mem.mp branchHit
      obtain ⟨eq,rest⟩ := List.cons.inj e
      change f u=i at eq; subst i
      rw [← rest] at hz
      exact ⟨⟨(label_range _).mp hi |>.1,(label_range _).mp hi |>.2,bit⟩,(ih _ hb).mp hz⟩
    · rintro ⟨⟨lo,hi,bit⟩,rest⟩
      apply List.mem_flatMap.mpr
      refine ⟨moveFor q u (f u),List.mem_map.mpr ⟨_,(label_range _).mpr ⟨lo,hi⟩,rfl⟩,?_⟩
      exact branch_mem.mpr ⟨bit,_,(ih _ hb).mpr rest,rfl⟩

/-- Every compatible assignment on the selected sites occurs among the generated words. -/
theorem assignment_mem (q : Nat) (f : Nat→Nat) (xs : List Nat) (mask : Nat)
    (bounds : ∀ v ∈ xs, v<4*q)
    (palette : ∀v∈xs, 1≤f v ∧ f v≤9 ∧ mask.testBit (key v (f v))=false)
    (distances : xs.Pairwise (fun u v => f u=f v → f u<flatDist q u v)) :
    xs.map f ∈ words (plan q xs) mask := (mem_codes q f xs mask bounds).mpr ⟨palette,distances⟩

private def vertex {q : Nat} (pos : 0<q) (i : Nat) : Vertex q :=
  (⟨i/4%q,Nat.mod_lt _ pos⟩,⟨i%4,by omega⟩)
private def index {q : Nat} (v : Vertex q) := 4*v.1.val+v.2.val

private theorem index_lt {q} (v : Vertex q) : index v<4*q := by
  have := v.1.isLt; have := v.2.isLt; unfold index; omega

private theorem vertex_index {q} (pos : 0<q) (v : Vertex q) : vertex pos (index v)=v := by
  have hv := v.1.isLt; have hr := v.2.isLt
  apply Prod.ext <;> apply Fin.ext
  · change (4*v.1.val+v.2.val)/4%q=v.1.val
    rw [show (4*v.1.val+v.2.val)/4=v.1.val by omega,Nat.mod_eq_of_lt hv]
  · change (4*v.1.val+v.2.val)%4=v.2.val; omega

private theorem index_vertex {q} (pos : 0<q) {i} (hi : i<4*q) : index (vertex pos i)=i := by
  change 4*(i/4%q)+i%4=i; rw [Nat.mod_eq_of_lt (by omega : i/4<q)]; omega

private theorem metric {q} (pos : 0<q) {i j : Nat} (hi : i<4*q) (hj : j<4*q) :
    torusDist (vertex pos i) (vertex pos j)=flatDist q i j := by
  simp [vertex,torusDist,flatDist,Nat.mod_eq_of_lt (by omega : i/4<q),
    Nat.mod_eq_of_lt (by omega : j/4<q)]

private def encode {q} (pos : 0<q) (c : Vertex q→Nat) :=
  (List.range (4*q)).map (fun i => c (vertex pos i))
private def toColor {q} (w : List Nat) (v : Vertex q) := w[index v]?.getD 0

private theorem recover {q} (pos : 0<q) (c : Vertex q→Nat) : toColor (encode pos c)=c := by
  funext v
  simp [toColor,encode,List.getElem?_range (index_lt v),vertex_index]

private theorem recover_word {q} (pos : 0<q) (w : List Nat) (size : w.length=4*q) :
    encode pos (toColor w)=w := by
  apply List.ext_getElem
  · simpa [encode] using size.symm
  · intro i _ hi
    have bound : i<4*q := by omega
    simp [encode,toColor,index_vertex pos bound,List.getElem?_eq_getElem hi]

private def allWords (q : Nat) := words (plan q (List.range (4*q))) 0

private theorem admissible {q} (pos : 0<q) (c : Vertex q→Nat) :
    encode pos c ∈ allWords q ↔ GraphPackingK 9 (torusEdge q) c := by
  change _ ↔ GraphPacking (torusEdge q) c
  rw [graphPacking_torus_iff]
  unfold allWords encode
  rw [mem_codes _ _ _ _ (fun _ h => List.mem_range.mp h)]
  constructor
  · rintro ⟨pal,pairs⟩
    have step {i j} (lt : i<j) (h : j<4*q) (e : c (vertex pos i)=c (vertex pos j)) :
        c (vertex pos i)<torusDist (vertex pos i) (vertex pos j) := by
      have p := List.pairwise_iff_getElem.mp pairs i j (by simp; omega) (by simpa) lt
      simp only [List.getElem_range] at p
      rw [metric pos (by omega) h]; exact p e
    constructor
    · intro v; obtain ⟨a,b,_⟩ := pal (index v) (List.mem_range.mpr (index_lt v))
      simpa only [vertex_index] using And.intro a b
    · intro u v ne eq
      have different : index u≠index v := by
        intro h; apply ne
        simpa only [vertex_index] using congrArg (vertex pos) h
      rcases Nat.lt_or_gt_of_ne different with lt|lt
      · have p := step lt (index_lt v) (by simpa only [vertex_index] using eq)
        simpa only [vertex_index] using p
      · have p := step lt (index_lt u) (by simpa only [vertex_index] using eq.symm)
        simpa only [vertex_index,← eq,torus_comm v u] using p
  · rintro ⟨pal,separated⟩
    constructor
    · intro i _; exact ⟨(pal _).1,(pal _).2,by simp⟩
    · apply List.pairwise_iff_getElem.mpr
      intro i j hi hj lt eq
      simp only [List.length_range] at hi hj
      simp only [List.getElem_range] at eq ⊢
      rw [← metric pos hi hj]
      apply separated _ _ _ eq
      intro h
      have same := congrArg index h
      rw [index_vertex pos hi,index_vertex pos hj] at same; omega

/-- Ranking the distinct accepted words gives a bijection from a finite interval. -/
theorem cardinality {q : Nat} (pos : 0<q) : HasCard (NineColors q) (total q) := by
  let ws := allWords q
  have sizes {w} (h : w∈ws) : w.length=4*q := by
    simpa only [plan,List.length_map,List.length_range] using word_length h
  have size : ws.length=total q := count_length _ _
  rw [← size]
  let rankMap (i : Fin ws.length) : NineColors q :=
    ⟨toColor ws[i.val],(admissible pos _).mp (by
      rw [recover_word pos _ (sizes (List.getElem_mem ..))]; exact List.getElem_mem ..)⟩
  have inverse (i : Fin ws.length) : encode pos (rankMap i).val=ws[i.val] :=
    recover_word pos _ (sizes (List.getElem_mem ..))
  refine ⟨rankMap,?_,?_⟩
  · intro i j eq
    have h := congrArg (fun a : NineColors q => encode pos a.val) eq
    change encode pos (rankMap i).val=encode pos (rankMap j).val at h
    rw [inverse,inverse] at h
    apply Fin.ext; apply List.getElem?_inj i.isLt (no_duplicates q _ 0)
    simp only [List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem j.isLt,h]
  · intro c
    obtain ⟨i,hi,val⟩ := List.mem_iff_getElem.mp ((admissible pos c.val).mpr c.property)
    refine ⟨⟨i,hi⟩,Subtype.ext ?_⟩
    change toColor ws[i]=c.val
    rw [show ws[i]=encode pos c.val from val,recover]

end FourRow.Paper.SmallCount
