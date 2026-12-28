import XuGap.ThresholdSupport

/-!
# Mixed physical rows and gauge-dependent bosonic multipliers

Every row may have its own continuous representative on the active
set. Representatives are only used to prove integrability.
-/

noncomputable section
open MeasureTheory Matrix
namespace XuGap
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01

def onOriginal (r : ActualU1FiniteRegulator) {E : Type*} [TopologicalSpace E]
    (f : r.gaugeConfig → E) : Prop :=
  ∃ g : r.gaugeConfig → E, Continuous g ∧ ∀ U, originalActive r U → f U = g U

variable {k : ℕ} {r : ActualU1FiniteRegulator}

theorem onOriginal_of_continuous {E : Type*} [TopologicalSpace E]
    {f : r.gaugeConfig → E} (hf : Continuous f) : onOriginal r f :=
  ⟨f,hf,fun _ _ => rfl⟩

theorem onOriginal_mul {f g : r.gaugeConfig → ℂ} (hf : onOriginal r f) (hg : onOriginal r g) :
    onOriginal r (fun U => f U * g U) := by
  obtain ⟨a,ha,ea⟩ := hf
  obtain ⟨b,hb,eb⟩ := hg
  exact ⟨_,ha.mul hb,fun U h => congrArg₂ (· * ·) (ea U h) (eb U h)⟩

theorem onOriginal_rows {B : r.gaugeConfig → Matrix (Fin k) r.slots ℂ}
    (h : ∀ j, onOriginal r (fun U => B U j)) : onOriginal r B := by
  choose g hg eg using h
  refine ⟨fun U => Matrix.of fun j => g j U,?_,?_⟩
  · exact continuous_pi hg
  intro U hU
  ext j i
  exact congrFun (eg j U hU) i

theorem onOriginal_field (r : ActualU1FiniteRegulator) (g : r.slots → ℂ) :
    onOriginal r (fun _ => r.physicalFieldRow g) := onOriginal_of_continuous continuous_const

theorem onOriginal_equation (r : ActualU1FiniteRegulator) (f : r.slots → ℂ) :
    onOriginal r (fun U => r.physicalEquationRow U f) :=
  ⟨_,actualEquationExtension_continuous r f,fun U h => (actualEquationExtension_eq r U f h).symm⟩

theorem onOriginal_current (r : ActualU1FiniteRegulator) (x : Site r.geometry.n) (μ α : Fin 4) :
    onOriginal r (fun U => supercurrentRow U x μ α) :=
  onOriginal_of_continuous (actual_supercurrentRow_continuous _ _ _)

theorem onOriginal_trace (r : ActualU1FiniteRegulator) (x : Site r.geometry.n) (α : Fin 4) :
    onOriginal r (fun U => curvatureTraceRow U x α) :=
  onOriginal_of_continuous (actual_curvatureTraceRow_continuous _ _)

theorem onOriginal_replacement {B : r.gaugeConfig → Matrix (Fin k) r.slots ℂ}
    {u : r.gaugeConfig → r.slots → ℂ} (hB : onOriginal r B) (hu : onOriginal r u) (j : Fin k) :
    onOriginal r (fun U => (B U).updateRow j (u U)) := by
  obtain ⟨A,hA,eA⟩ := hB
  obtain ⟨v,hv,ev⟩ := hu
  exact ⟨_,hA.matrix_updateRow j hv,fun U h => by dsimp only; rw [eA U h,ev U h]⟩

theorem onOriginal_vector {f : r.gaugeConfig → r.slots → ℂ} (hf : onOriginal r f) :
    onOriginal r (fun U => equationVector r.spacing (f U)) := by
  obtain ⟨g,hg,eg⟩ := hf
  refine ⟨fun U => equationVector r.spacing (g U),?_,fun U h => by dsimp only; rw [eg U h]⟩
  exact continuous_const.smul (continuous_const.matrix_mulVec hg)

theorem onOriginal_contact {u v : r.gaugeConfig → r.slots → ℂ}
    (hu : onOriginal r u) (hv : onOriginal r v) : onOriginal r (fun U => u U ⬝ᵥ v U) := by
  obtain ⟨a,ha,ea⟩ := hu
  obtain ⟨b,hb,eb⟩ := hv
  refine ⟨fun U => a U ⬝ᵥ b U,?_,fun U h => by dsimp only; rw [ea U h,eb U h]⟩
  exact continuous_finset_sum _ fun i _ =>
    ((continuous_apply i).comp ha).mul ((continuous_apply i).comp hb)

theorem onOriginal_occupied {B : r.gaugeConfig → Matrix (Fin k) r.slots ℂ}
    {v : r.gaugeConfig → r.slots → ℂ} (hB : onOriginal r B) (hv : onOriginal r v) (j : Fin k) :
    onOriginal r (fun U => (B U *ᵥ v U) j) := by
  obtain ⟨A,hA,eA⟩ := hB
  obtain ⟨a,ha,ea⟩ := hv
  exact ⟨_,(continuous_apply j).comp (hA.matrix_mulVec ha),
    fun U h => by dsimp only; rw [eA U h,ea U h]; rfl⟩

end XuGap

#print axioms XuGap.onOriginal_of_continuous
#print axioms XuGap.onOriginal_mul
#print axioms XuGap.onOriginal_rows
#print axioms XuGap.onOriginal_field
#print axioms XuGap.onOriginal_equation
#print axioms XuGap.onOriginal_current
#print axioms XuGap.onOriginal_trace
#print axioms XuGap.onOriginal_replacement
#print axioms XuGap.onOriginal_vector
#print axioms XuGap.onOriginal_contact
#print axioms XuGap.onOriginal_occupied
