import JointPairing
import ScalarVacuum

/-!
# Complex translation of a chiral pair

Nonnegative imaginary time inserts exp(-t H). At zero imaginary
time the kernel agrees with the actual translations, with the
sign fixed by the physical measure.
-/
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Continuum

set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}
    {r c e : ℝ}
local notation "OpH" => H →L[ℂ] H


open Compose
open scoped InnerProduct
variable {g : Generators m} {φ : Grading s} (q : Charges g φ)
    {x y : D} {a b : H} {A B : Ops D}

open Spectral
open scoped ENNReal
attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul
variable (T : SL2 → H ≃ₗᵢ[ℂ] H) (unit : ∀ v, T 1 v = v)
    (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))


def euclideanKernel (t : ℝ) (u p : Four) : ℂ :=
  (Real.exp (-(t*p.1)) : ℂ) * phase u p

theorem euclidean_zero (t : ℝ) (u : Four) : euclideanKernel t u 0 = 1 := by
  simp [euclideanKernel,phase]

include q in
theorem kernel_translation (u : Four) (a b : H) :
    jointPairing m a b (euclideanKernel 0 u) = ⟪a,m.U (-merge u) b⟫_ℂ := by
  rw [show euclideanKernel 0 u = phase u by funext p; simp [euclideanKernel]]
  exact pairing_translation q u a b

include q in
theorem kernel_integrable {t : ℝ} (ht : 0 ≤ t) (u : Four) (v : H) :
    Integrable (euclideanKernel t u) (physicalMeasure m v) := by
  obtain ⟨X,ms,η,S,action⟩ := charged_model q
  rw [physical_measure action]
  have hp : Continuous (fun p : Four => Spectral.pair p u) :=
    (continuous_fst.mul continuous_const).add (continuous_const.inner continuous_snd)
  have hc : Continuous (euclideanKernel t u) := by
    unfold euclideanKernel phase
    exact (Complex.continuous_ofReal.comp (continuous_const.mul continuous_fst).neg.rexp).mul
      (((Complex.continuous_ofReal.comp hp).mul continuous_const).cexp)
  refine (integrable_const (μ := S.μ v) (1:ℝ)).mono' hc.aestronglyMeasurable ?_
  filter_upwards [S.support_ae v] with p h
  rw [euclideanKernel,norm_mul,phase,Complex.norm_exp_ofReal_mul_I,mul_one,
    Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht (S.nonnegative p h)))

include unit mul strong motion in
theorem euclidean_pair (A : Ops D) (B : Module.End ℂ D)
    (ha : ∀ i, q.physical.dotted i false A.act = 0)
    (hb : ∀ i, q.physical.dotted i false B = 0) {t : ℝ} (ht : 0 ≤ t) (u : Four) :
    jointPairing m (A.dagger.act s.Ω) (B s.Ω) (euclideanKernel t u) =
      ⟪s.Ω,A.act s.Ω⟫_ℂ * ⟪s.Ω,B s.Ω⟫_ℂ := by
  obtain ⟨hx,hy⟩ := chiral_vectors q A B ha hb
  rw [chiral_pairing q T unit mul strong motion hx hy (kernel_integrable q ht u),
    euclidean_zero,one_mul,adjoint_pair]

#print axioms XuGap.EnergyUnits.euclidean_zero
#print axioms XuGap.EnergyUnits.kernel_translation
#print axioms XuGap.EnergyUnits.kernel_integrable
#print axioms XuGap.EnergyUnits.euclidean_pair
end EnergyUnits
end XuGap
