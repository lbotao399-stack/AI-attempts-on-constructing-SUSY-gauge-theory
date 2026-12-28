import XuGap.RadialScale
import XuGap.ActualEndpoint

/-!
# The actual displacement under the transfer test

The derivative in log radius supplies the fifth power. The change
of units returns a uniform integrable majorant in physical units.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}

open Real
variable {u z : WeylPair} {f a d b : V} {c t : ℝ} {χ : CompactTransfer} {R S : ℝ}

def MultipletChart.scaledM (x : Spatial) (f a d b : V) (e : GapScale) :=
  magnify 5 (C.lineM x f a d b (e:ℝ)⁻¹) e

theorem MultipletChart.scaledM_eq (x : Spatial) (f a d b : V) (ht : 0 < t) (c : ℝ) :
    C.scaledM x f a d b (scaleOf (exp t)⁻¹) (exp t*c) =
      (↑(exp t^(4:ℝ)) : ℂ) • C.logM x f a d b c t := by
  rw [scaledM,magnify,scaleOf_radius ht.le,inv_inv,
    mul_comm (exp t) c,mul_assoc,mul_inv_cancel₀ (exp_pos t).ne',mul_one,
    logM,smul_smul,← Complex.ofReal_mul,
    show (5:ℝ) = 4+1 by norm_num,Real.rpow_add (exp_pos t),Real.rpow_one]

variable {C} (A : MovingSite F x u z f (F.rayCurrent u)
  (F.oneForm (spaceVector x) (conj u)) b)

include A in
theorem MultipletChart.radialM (hx : x ≠ 0) (T : CapLift Z.action)
    (hu : spinRay u 0 = 1) (p : TransferPatch χ (spinRay u) R)
    (h : EvenWeight Z 2 u (C.scaledM x f (F.rayCurrent u)
      (F.oneForm (spaceVector x) (conj u)) b)) :
    RadialShell J.interior (Z.fields.vacuum : H) S (C.outerM χ x f u b) := by
  obtain ⟨K,hk⟩ := h.radial_family T hu
  apply radial_shell_estimate p (fun t ht => Classical.choice (hk t ht))
    (fun c _ _ δ _ _ => C.outer_integrable A χ hx c δ)
  intro c hc _ δ _ _ t ht
  rw [Z.radial_read _ _ hc ht.1,C.scaledM_eq _ _ _ _ _ ht.1,map_smul]
  rfl

#print axioms XuGap.MultipletChart.scaledM_eq
#print axioms XuGap.MultipletChart.radialM

end XuGap
