import XuGap.MixedReading

/-!
# The determinant signs in the null contraction of the two-form
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

def spinWedge (u x : WeylPair) : ℂ := u 0*x 1 - u 1*x 0

theorem spinWedge_scale_left (u x : WeylPair) (c : ℂ) :
    spinWedge (c • u) x = c * spinWedge u x := by
  simp only [spinWedge,Pi.smul_apply,smul_eq_mul]
  ring

theorem spinWedge_scale_right (u x : WeylPair) (c : ℂ) :
    spinWedge u (c • x) = c * spinWedge u x := by
  simp only [spinWedge,Pi.smul_apply,smul_eq_mul]
  ring

theorem unitSpin.wedge {M : Module.End ℂ WeylPair} (h : unitSpin M) (u x : WeylPair) :
    spinWedge (M u) (M x) = spinWedge u x := by
  have k (v : WeylPair) : M v = v 0 • M (spinUnit 0) + v 1 • M (spinUnit 1) := by
    rw [← map_smul,← map_smul,← map_add]
    congr 1
    funext i
    fin_cases i <;> simp [spinUnit,Pi.single_apply]
  rw [k u,k x]
  simp only [spinWedge,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  unfold unitSpin at h
  linear_combination (u 0*x 1-u 1*x 0) * h

theorem PointMultiplet.curl_read_column (F : PointMultiplet Z.fields.susy V τ)
    (y z : WeylPair) (b : V) (i k : Fin 2) (t : WeylPair) :
    spinEval t (fun j => F.curlPart y z b i k (spinUnit j)) = F.curlPart y z b i k t := by
  simp [spinEval,curlPart,spinUnit,Pi.single_apply]
  split_ifs <;> module

set_option maxHeartbeats 600000 in
theorem PointMultiplet.primitive_ray (F : PointMultiplet Z.fields.susy V τ) (x u z : WeylPair)
    (b : V) :
    F.movingPrimitive (spinRay x) u (conj z) b =
      (conj (spinWedge x z) * spinWedge u x) • b +
        conj (spinWedge u x) • F.mixedReading x u := by
  rw [movingPrimitive,← F.mixed_read]
  simp only [directionRead_ray,F.curl_read_column]
  simp [spinEval,curlPart,spinWedge]
  module

#print axioms XuGap.spinWedge_scale_left
#print axioms XuGap.spinWedge_scale_right
#print axioms XuGap.unitSpin.wedge
#print axioms XuGap.PointMultiplet.curl_read_column
#print axioms XuGap.PointMultiplet.primitive_ray

end XuGap
