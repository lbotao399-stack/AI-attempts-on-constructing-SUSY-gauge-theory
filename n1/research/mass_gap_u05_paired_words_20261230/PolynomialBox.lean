import PairedWords.FactorBox

/-! The definition by dimension, including the span and all implicit linear combinations, implies the same locality statement. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.Exchange
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {S T : Set (Site n)}
open LatticeMove XuGap.ActualMicroscopicRowsU01
variable {D r : ℕ} {x y z : Site n} {U V : Config n}

theorem word_box (a : ℝ) (l : List Factor) (h : wordWeight l ≤ D) :
    InPatch x D (fun U => polyAt a U x (LatticeGap.word l)) := by
  induction l with
  | nil =>
    simp only [LatticeGap.word,List.map_nil,List.prod_nil,map_one]
    exact ⟨fun U => local_one _,fun _ _ _ => rfl⟩
  | cons p l ih =>
    have hb : p.1.weight + wordWeight l ≤ D := by simpa only [wordWeight,List.map_cons,List.sum_cons] using h
    have hp := factor_box (x := x) (D := D) p (by omega)
    have hl := ih (by omega)
    simp only [LatticeGap.word,List.map_cons,List.prod_cons,map_mul,polyAt,FreeAlgebra.lift_ι_apply]
    exact (hp.scale _).multiply hl

theorem poly_box (a : ℝ) {P : Raw} (h : P ∈ rawDim D) :
    InPatch x D (fun U => polyAt a U x P) := by
  induction h using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨l,_,hl,rfl⟩ := hp
    exact word_box a l hl
  | zero =>
    simp only [map_zero]
    exact ⟨fun _ => Submodule.zero_mem _,fun _ _ _ => rfl⟩
  | add p q _ _ hp hq =>
    simp only [map_add]
    exact ⟨fun U => Submodule.add_mem _ (hp.1 U) (hq.1 U),
      fun U V e => congrArg₂ (· + ·) (hp.2 U V e) (hq.2 U V e)⟩
  | smul c p _ hp =>
    simp only [map_smul]
    exact hp.scale _

#print axioms PairedWords.word_box
#print axioms PairedWords.poly_box

end PairedWords
end
