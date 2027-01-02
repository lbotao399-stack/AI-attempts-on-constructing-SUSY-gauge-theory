import Su2Spatial.CellAlgebra

/-! Translations and the anti-linear reflection preserve the finite algebra on the integer cover. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

open Torus
variable {b d k : ℕ} {c a : BoxScalar} {P Q : BoxTest}
variable {r : ℕ → FixedRegulator} {m : ℝ}

theorem cellTest.translate {y : CoverSite} (h : cellTest b P) (hy : inCell d y) :
    cellTest (b+d) (fun r => moveSource r (Torus.translate y) (P r)) := by
  induction h with
  | zero =>
    convert cellTest.zero (b:=b+d) using 1
    funext r U
    simp [moveSource]
  | add _ _ hu hv =>
    convert hu.add hv using 1
    funext r U
    simp only [moveSource,Pi.add_apply,map_add]
  | word c v hc hb hv =>
    convert cellTest.word _ (fun j => ((v j).1+y,(v j).2)) (hc.translate hy)
      (hb.move y) (fun j => (hv j).add hy) using 1
    funext r
    simp only [localWord,source_move_word,box_translate]
    rfl

theorem cellTest.reflection (h : cellTest b P) :
    cellTest (b+1) (fun r => reflected r (P r)) := by
  induction h with
  | zero =>
    convert cellTest.zero (b:=b+1) using 1
    funext r
    simpa using reflected_smul r 0 (1 : SourcePolynomial r)
  | add _ _ hf hg =>
    simp only [Pi.add_apply,reflected_add]
    exact hf.add hg
  | @word k c v hc hb hv =>
    let x : Fin k → CoverSlot := fun i => (reverseTime (v i.rev).1 + coverStep 3,
      (v i.rev).2.1.rev,(v i.rev).2.2)
    let a := fun i : Fin k =>
      if (v i.rev).2.1 = 0 ∨ (v i.rev).2.1 = 3 then (-1:ℂ) else 1
    have hx : ∀ i, inCell (b+1) (x i).1 := fun i => (hv i.rev).reverse.add (inCell.step 3)
    convert (cellTest.word _ x hc.reflected hb.reflect hx).smul (∏ i, a i) using 1
    funext r U
    simp only [localWord,source_reflected_word,Pi.smul_apply,insertion,box_reflected,
      blade_scale,smul_smul,x,a]
    rw [mul_comm]

end Thermal.Su2Construction
end
