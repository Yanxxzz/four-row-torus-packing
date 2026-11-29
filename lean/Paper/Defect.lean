import Paper.SingleTen

namespace FourRow.Paper

def holeLayout (pairs : Array (Nat×Nat)) : Layout := fun j r =>
  let tag := low j r.val
  if tag=0 then
    let p := pairs[j/2]?.getD (0,0)
    if r.val=1 then p.1 else p.2
  else tag

def padP := holeLayout #[(4,5),(6,7),(5,4),(9,8),(4,5),(6,7),(5,4),(8,9)]
def padQ := holeLayout #[(4,5),(9,7),(5,4),(8,6),(4,5),(7,9),(5,4),(6,8)]
def seed20 := holeLayout #[(4,5),(6,8),(5,7),(10,4),(9,6),(4,5),(8,7),(6,4),(5,10),(7,9)]
def seed24 := holeLayout #[(4,5),(9,7),(5,6),(8,4),(7,5),(6,9),(10,4),(5,7),(4,6),(8,5),(7,4),(6,10)]
def seed28 := holeLayout #[(4,5),(6,7),(5,4),(9,8),(4,6),(5,10),(7,4),(6,5),(9,8),(5,7),(4,6),(10,5),(7,4),(8,9)]
def seed36 := holeLayout #[(4,5),(6,7),(5,4),(9,8),(4,5),(6,7),(5,4),(8,9),(4,6),(5,10),(7,4),(6,5),(9,8),(5,7),(4,6),(10,5),(7,4),(8,9)]

def TemplateAt (a : Layout) := ∀j r, low j r.val≠0 → a j r=low j r.val
theorem template_layout (pairs) : TemplateAt (holeLayout pairs) := fun _ _ nz => by simp [holeLayout,nz]
theorem template_ring {q} {a : Layout} (t : TemplateAt a) : ExtendsF (@ringColor a q) := fun v => t _ v.2

theorem pad_template {b} (db : 4∣b) {B P : Layout} (hb : TemplateAt B) (hp : TemplateAt P) :
    TemplateAt (padded b 16 B P) := by
  intro j r nz; by_cases small : j<b
  · simpa [padded,small] using hb j r nz
  · have same : low ((j-b)%16) r.val=low j r.val := by
      obtain ⟨k,e⟩ := db; unfold low; rw [show (j-b)%16%4=j%4 by omega]
    rw [padded,if_neg small]; exact (hp _ r (same.symm ▸ nz)).trans same

theorem pad_hits {b t : Nat} (B P : Layout) (clean : ∀j : Fin 16,∀r : Fin 4,P j.val r≠10) :
    hits10 (b+t*16) (padded b 16 B P)=hits10 b B := by
  unfold hits10
  rw [show 4*(b+t*16)=4*b+(4*(t*16)) by omega,List.range_add,List.filter_append]
  have front : (List.range (4*b)).filter (fun u => padded b 16 B P (u/4) ⟨u%4,by omega⟩ == 10)=
      (List.range (4*b)).filter (fun u => B (u/4) ⟨u%4,by omega⟩ == 10) := by
    apply List.filter_congr; intro u hu; have := List.mem_range.mp hu; simp [padded,show u/4<b by omega]
  rw [front]; apply List.append_right_eq_self.mpr
  apply List.filter_eq_nil_iff.mpr
  intro u hu; obtain ⟨v,_,rfl⟩ := List.mem_map.mp hu
  simp [padded,show ¬(4*b+v)/4<b by omega]; exact clean ⟨_,by omega⟩ _

def Attains (q : Nat) (pos : 0<q) (n : Nat) :=
  ∃ c : Vertex q→Nat, GraphPackingK 10 (torusEdge q) c ∧ ExtendsF c ∧ num10 pos c=n
def DefectNumber (q : Nat) (pos : 0<q) (n : Nat) := Attains q pos n ∧ ∀m,Attains q pos m → n≤m

private theorem attain_cast {a b k : Nat} {ha : 0<a} {hb : 0<b} (e : a=b) (h : Attains a ha k) : Attains b hb k := by
  cases e; exact h

private theorem mk_family {b n : Nat} (B P : Layout) (db : 4∣b) (hb : 10≤b)
    (fB : TemplateAt B) (fP : TemplateAt P) (base : Checked b 10 B) (pad : Checked 16 10 P)
    (joined : Checked (b+16) 10 (join b B P)) (doubled : Checked 32 10 (join 16 P P))
    (clean : ∀j : Fin 16,∀r : Fin 4,P j.val r≠10) (num : (hits10 b B).length=n) (t : Nat) :
    Attains (b+t*16) (by omega) n := by
  let a := padded b 16 B P
  refine ⟨@ringColor a (b+t*16),seam B P (by omega) (by decide) hb (by decide)
    (checked_valid base) (checked_valid pad) (checked_valid joined) (checked_valid doubled) t,
    template_ring (pad_template db fB fP),?_⟩
  rw [num10_ring,pad_hits B P clean]; exact num

private theorem family16 (t : Nat) : Attains (16+t*16) (by omega) 0 :=
  mk_family padP padP (by decide) (by decide) (template_layout _) (template_layout _)
    (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide) t

private theorem family24 (t : Nat) : Attains (24+t*16) (by omega) 2 :=
  mk_family seed24 padQ (by decide) (by decide) (template_layout _) (template_layout _)
    (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide) t

private theorem family28 (t : Nat) : Attains (28+t*16) (by omega) 2 :=
  mk_family seed28 padP (by decide) (by decide) (template_layout _) (template_layout _)
    (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide) t

private theorem family36 (t : Nat) : Attains (36+t*16) (by omega) 2 :=
  mk_family seed36 padP (by decide) (by decide) (template_layout _) (template_layout _)
    (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide) t

private theorem family20 : Attains 20 (by decide) 2 := by
  exact ⟨_,checked_valid (by native_decide : Checked 20 10 seed20),template_ring (template_layout _),
    (num10_ring (by decide) seed20).trans (by native_decide)⟩

theorem fixed_defect {q : Nat} (hq : 16≤q) (dvd : 4∣q) :
    DefectNumber q (by omega) (if 16∣q then 0 else 2) := by
  by_cases mult : 16∣q
  · rw [if_pos mult]
    have e : 16+(q/16-1)*16=q := by obtain ⟨s,h⟩ := mult; omega
    exact ⟨attain_cast e (family16 (q/16-1)),fun _ _ => Nat.zero_le _⟩
  · rw [if_neg mult]
    constructor
    · obtain ⟨d,hd⟩ := dvd
      have md : q%16≠0 := fun h => mult (Nat.dvd_of_mod_eq_zero h)
      by_cases is20 : q=20
      · exact attain_cast is20.symm family20
      · have cases : 24+(q/16-1)*16=q ∨ 28+(q/16-1)*16=q ∨ 36+(q/16-2)*16=q := by omega
        rcases cases with e|e|e
        · exact attain_cast e (family24 (q/16-1))
        · exact attain_cast e (family28 (q/16-1))
        · exact attain_cast e (family36 (q/16-2))
    · rintro m ⟨c,packed,ext,num⟩
      have nz : m≠0 := fun e => mult ((nine_iff_sixteen_dvd (by omega)).mp ⟨c,zero_nine _ packed (num.trans e)⟩)
      have no : m≠1 := fun e => mult (one_ten_forces_period hq dvd packed ext (num.trans e))
      omega

end FourRow.Paper
