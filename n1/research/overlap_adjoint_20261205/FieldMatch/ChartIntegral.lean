import RealCompact
import ChartDerivative
import LocalBounds.PointVariation

/-!
# The physical moving point form and arbitrary compact tests
-/
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Matrix MatrixGroups
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Motion Generators Sector Charges hookTests)

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

theorem tested_same {H V τ : Type} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {U : Submodule ℂ H}
    {S S' : Superalgebra U} (same : S' = S) (M : PointMultiplet S V τ) (f : τ) (v : V) :
    D1.tested (sameFields same M) f v = M.smear f false v + M.smear f true v := by
  cases same
  rfl

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z : ContinuumSector J L ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
    {s : Sector J.resolution.smooth} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} (q : Charges g P.grade)
    {encode : Hook.S → τ} {e : ℝ}

theorem translate_cancel (same : q.physical = Z.fields.susy)
    (t : Spacetime) (x : J.resolution.smooth) :
    J.translate (coordinates.symm t) (m.move t x) = x := by
  obtain ⟨w,rfl⟩ := coordinates.surjective t
  apply Subtype.ext
  rw [ContinuousLinearEquiv.symm_apply_apply]
  change J.move w (m.U (coordinates w) x) = (x:H)
  rw [translation_match q same,← ContinuousLinearMap.mul_apply,← J.move_add,
    add_neg_cancel,J.move_zero,ContinuousLinearMap.one_apply]

theorem label_read (same : q.physical = Z.fields.susy) (i : ι)
    (x y : J.resolution.smooth) (t : Spacetime) :
    (Z.fields.form i).read (coordinates.symm t) x y =
      (Z.fields.form i).read 0 (m.move t x) (m.move t y) := by
  have h := Z.translate i 0 (coordinates.symm t) (m.move t x) (m.move t y)
  rw [zero_add,translate_cancel q same,translate_cancel q same] at h
  exact h

theorem tested_integral (same : q.physical = Z.fields.susy) (split : splitTests C encode)
    {f : Hook.S} (hf : HasCompactSupport f.val) (v : V) (x y : J.resolution.smooth) :
    ⟪x,D1.tested (sameFields same F) (encode f) v y⟫_ℂ =
      ∫ t, (f.val t : ℂ) * C.point v (m.move t x) (m.move t y) := by
  have k (p : Bool) : Integrable (fun t => (f.val t : ℂ) *
      (Z.fields.form (C.label p v)).read (coordinates.symm t) x y) :=
    ((Complex.continuous_ofReal.comp (hookTests.smooth f).continuous).mul
      (((Z.fields.form (C.label p v)).continuous x y).comp coordinates.symm.continuous)
      ).integrable_of_hasCompactSupport
        (hf.comp_left (g := Complex.ofReal) (by simp)).mul_right
  rw [tested_same,LinearMap.add_apply,inner_add_right,real_integral split hf,
    real_integral split hf,← integral_add (k false) (k true)]
  apply integral_congr_ae
  filter_upwards with t
  rw [label_read q same,label_read q same,← mul_add]
  rfl

theorem matrix_read (same : q.physical = Z.fields.susy) (C : MultipletChart Z F)
    (he : 0 < e) (v : V) (x y : H) (t : Spacetime) :
    ⟪x,(m.tr e).orbit (chartRead C e v) t y⟫_ℂ =
      C.point v (m.move t (s.cut.core he.le x)) (m.move t (s.cut.core he.le y)) := by
  have l : (J.input e).includeBand (ContinuousLinearMap.adjoint ((m.tr e).L t) x) =
      m.move t (s.cut.core he.le x) := by
    rw [← shared_cut q same he.le]
    exact Subtype.ext (m.left e he t x)
  have r : (J.input e).includeBand ((m.tr e).R t y) =
      m.move t (s.cut.core he.le y) := by
    rw [← shared_cut q same he.le]
    exact Subtype.ext (m.right e he t y)
  have k (p : Bool) : C.part p e v =
      physicalPoint (Z.fields.form (C.label p v)) e 0 := rfl
  have a : chartRead C e v = C.full v e := rfl
  rw [Translations.orbit,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ← ContinuousLinearMap.adjoint_inner_left,a,C.split,k,k,ContinuousLinearMap.add_apply,
    inner_add_right,physicalPoint_element,physicalPoint_element,l,r]
  rfl

#print axioms XuGap.EnergyUnits.tested_same
#print axioms XuGap.EnergyUnits.translate_cancel
#print axioms XuGap.EnergyUnits.label_read
#print axioms XuGap.EnergyUnits.tested_integral
#print axioms XuGap.EnergyUnits.matrix_read
end EnergyUnits
end XuGap
