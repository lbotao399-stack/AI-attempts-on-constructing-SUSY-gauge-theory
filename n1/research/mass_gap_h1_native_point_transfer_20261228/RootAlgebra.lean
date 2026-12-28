import D4Bridge.PivotCover
import D4Bridge.SpinPivot

/-! A variable matrix acts regularly when it transports every regular family of linear tests. This avoids choosing coordinates on the field space. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
variable {X : Type} {R : Subalgebra ℂ (X → ℂ)} {A : Λ →* Module.End ℂ V}

def shearPolynomial (B : SpinKinematics Z.action) (A : Λ →* Module.End ℂ V) : Prop :=
  ∀ v, ∃ (n : ℕ) (p q : Fin n → ℕ) (w : Fin n → V), ∀ (g : Λ) (z : ℂ),
    B.matrix g = upperSpin z → A g v = ∑ i, (z^(p i)*(conj z)^(q i)) • w i

def regularAction (R : Subalgebra ℂ (X → ℂ)) (A : Λ →* Module.End ℂ V) (g : X → Λ) : Prop :=
  ∀ P : X → Module.Dual ℂ V, (∀ v, (fun x => P x v) ∈ R) →
    ∀ v, (fun x => P x (A (g x) v)) ∈ R

omit [TopologicalSpace Λ] [MeasurableSpace Λ] in
theorem regular_constant (g : Λ) : regularAction R A (fun _ : X => g) :=
  fun _ p v => p (A g v)

omit [TopologicalSpace Λ] [MeasurableSpace Λ] in
theorem regular_mul {g l : X → Λ} (p : regularAction R A g) (q : regularAction R A l) :
    regularAction R A (fun x => g x*l x) := by
  intro P h v
  simp only [map_mul,Module.End.mul_apply]
  exact q (fun x => (P x).comp (A (g x))) (p P h) v

theorem shear_factors (h : shearPolynomial B A) {g l : Λ} (e : B.matrix g = B.matrix l) :
    A g = A l := by
  have k : B.matrix (l⁻¹*g) = upperSpin 0 := by
    rw [map_mul,e,← map_mul,inv_mul_cancel,map_one]
    apply columns_ext
    intro i
    fin_cases i
    · exact (upper_first _).symm
    · change spinUnit 1 = upperSpin 0 (spinUnit 1)
      rw [upper_second,zero_smul,zero_add]
  apply LinearMap.ext
  intro v
  obtain ⟨n,p,q,w,b⟩ := h v
  have d := congrArg (A l) ((b (l⁻¹*g) 0 k).trans (b 1 0 (by
    rw [← k,map_mul,e,← map_mul,inv_mul_cancel])).symm)
  rwa [← Module.End.mul_apply,← map_mul,mul_inv_cancel_left,map_one,Module.End.one_apply] at d

theorem regular_shear (h : shearPolynomial B A) {z : X → ℂ}
    (hz : z ∈ R) (hc : (fun x => conj (z x)) ∈ R) :
    regularAction R A (fun x => upperLift B (z x)) := by
  intro P e v
  obtain ⟨n,p,q,w,r⟩ := h v
  have d : (fun x => P x (A (upperLift B (z x)) v)) =
      ∑ i, (z ^ (p i) * (fun x => conj (z x)) ^ (q i)) * (fun x => P x (w i)) := by
    funext x
    rw [r _ _ (upper_matrix B (z x))]
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.mul_apply,Pi.pow_apply,smul_eq_mul]
  rw [d]
  exact Subalgebra.sum_mem R fun i _ =>
    R.mul_mem (R.mul_mem (R.pow_mem hz _) (R.pow_mem hc _)) (e _)

#print axioms XuGap.NativeSchwartz.shearPolynomial
#print axioms XuGap.NativeSchwartz.regularAction
#print axioms XuGap.NativeSchwartz.regular_constant
#print axioms XuGap.NativeSchwartz.regular_mul
#print axioms XuGap.NativeSchwartz.shear_factors
#print axioms XuGap.NativeSchwartz.regular_shear
end XuGap.NativeSchwartz
