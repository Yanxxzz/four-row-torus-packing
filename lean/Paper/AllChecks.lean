import Paper.WeightedData
import Paper.Marks

namespace FourRow.Paper

private def localCheck (i : Fin markData.length) :=
  let (w,gs,ss) := markData[i.val]
  let xs := holes 0 w
  let limits := gs++ss
  let tree := Weighted.trees[i.val]?.getD .empty
  capsOK linearDist xs (Weighted.orderedCaps limits) &&
    Weighted.verify xs (Weighted.makeOptions linearDist xs limits) tree

private theorem checked : ∀i : Fin markData.length,localCheck i=true := by native_decide

theorem certified_obstructions : RejectsPatterns := by
  intro w gs ss hm c pack
  obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp hm
  have ck := checked ⟨j,hj⟩; unfold localCheck at ck
  change markData.get ⟨j,hj⟩ = (w,gs,ss) at e
  simp only [e,Bool.and_eq_true] at ck
  exact Weighted.verify_excludes _ pack.palette (Weighted.initial_covers (gs++ss) pack ck.1) ck.2

end FourRow.Paper
