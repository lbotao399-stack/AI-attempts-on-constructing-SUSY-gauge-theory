import XuGap.PhysicalDisplacement
import XuGap.Initial

/-!
# The physical inward motion on every positive band

Use the logarithm of inverse radius on the collision side of the unit
sphere. The outer commutators act only after restriction of each primitive.
No derivative on the completed space of weighted operators is required.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap


variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {x : Spatial} {u z : WeylPair} {s a d b : V} {c : ℝ}
    (C : MultipletChart Z F) (h : MovingSite F x u z s a d b)

include h in
theorem MovingSite.inward_derivative (hx : x ≠ 0) (hc : 0 < c) (t : ℝ) :
    HasDerivAt (fun w => C.lineW x s a (Real.exp (-w)) c)
      (-(J.rayAct u c (C.logN x s d c (-t)) +
        bandAct (Z.spinBandBar c (conj z)) false (C.logM x s a d b c (-t)))) t := by
  have e := (h.outward C hx hc (-t)).scomp t (hasDerivAt_id' t).neg
  simpa only [Function.comp_def,neg_smul,one_smul] using e

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [CompleteSpace E]

include h in
theorem MovingSite.inward_integral (hx : x ≠ 0) (hc : 0 < c)
    (cut : E →L[ℂ] (H →L[ℂ] H)) (N M : WilsonWord E)
    (hn : ∀ t, 0 ≤ t → cut (N.field t) = C.logN x s d c (-t))
    (hm : ∀ t, 0 ≤ t → cut (M.field t) = C.logM x s a d b c (-t))
    {y : ℝ} (hy : 0 ≤ y) :
    C.lineW x s a 1 c = C.lineW x s a (Real.exp (-y)) c +
      (J.rayAct u c (cut (∫ t in (0:ℝ)..y, N.field t)) +
        bandAct (Z.spinBandBar c (conj z)) false (cut (∫ t in (0:ℝ)..y, M.field t))) := by
  let p := (J.rayAct u c).comp cut
  let q := (bandAct (Z.spinBandBar c (conj z)) false).comp cut
  have hd (t : ℝ) (ht : t ∈ Set.uIcc 0 y) :
      HasDerivAt (fun w => -C.lineW x s a (Real.exp (-w)) c)
        (p (N.field t) + q (M.field t)) t := by
    rw [Set.uIcc_of_le hy] at ht
    simpa only [p,q,ContinuousLinearMap.comp_apply,hn _ ht.1,hm _ ht.1,neg_neg] using
      (h.inward_derivative C hx hc t).neg
  have a₁ := log_displacement p q _ _ _ _ _ (N.field_local hy) (M.field_local hy) hd
  simp only [neg_zero,Real.exp_zero,p,q,ContinuousLinearMap.comp_apply] at a₁
  rw [← a₁]
  abel

#print axioms XuGap.MovingSite.inward_derivative
#print axioms XuGap.MovingSite.inward_integral

end XuGap
