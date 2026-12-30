import Calibration.Limits
import Calibration.Slope

/-! Scalar coordinates and their limits for one moving basis test. The energy cuts and vectors are auxiliary proof variables. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.Calibration

set_option maxHeartbeats 600000

open XuGap.VacuumStress
open NativeSchwartz VacuumTests

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {Z : ContinuumSector J Λ ι} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet Z.fields.susy V τ} {C : MultipletChart Z F}
variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    (P : PointParity R) {K : TensorBasis V} {z : ℕ → Momentum}

def observedColumn (C : MultipletChart Z F) (K : TensorBasis V) (z : ℕ → Momentum)
    (κ : ℝ) (i : Test K) (n : ℕ) : H :=
  sample C (fzStress F κ) (C.label i.1 (K.basis i.2.1)) i.2.2.1 (z i.2.2.2) n

def coord (C : MultipletChart Z F) (K : TensorBasis V) (z : ℕ → Momentum)
    (κ : ℝ) (i : Test K) (m : ℕ) (u : H) (n : ℕ) : ℂ :=
  ⟪u,J.cut m (observedColumn C K z κ i n)⟫_ℂ

def value (C : MultipletChart Z F) (K : TensorBasis V) (z : ℕ → Momentum)
    (κ : ℝ) (i : Test K) (m : ℕ) (u : H) : ℂ :=
  limUnder atTop (coord C K z κ i m u)

def sensitivity (C : MultipletChart Z F) (K : TensorBasis V) (z : ℕ → Momentum)
    (i : Test K) (m : ℕ) (u : H) : ℂ :=
  value C K z 1 i m u - value C K z 0 i m u

include P in
theorem coord_limit (κ : ℝ) (i : Test K) (m : ℕ) (u : H) :
    Tendsto (coord C K z κ i m u) atTop (𝓝 (value C K z κ i m u)) := by
  obtain ⟨y,hy⟩ := sample_limit P κ (C.label i.1 (K.basis i.2.1)) i.2.2.1 (z i.2.2.2) m u
  change Tendsto (coord C K z κ i m u) atTop (𝓝 y) at hy
  rwa [value,hy.limUnder_eq]

include P in
theorem sensitivity_limit (i : Test K) (m : ℕ) (u : H) :
    Tendsto (fun n => coord C K z 1 i m u n - coord C K z 0 i m u n) atTop
      (𝓝 (sensitivity C K z i m u)) :=
  (coord_limit P 1 i m u).sub (coord_limit P 0 i m u)

omit [MeasurableSpace Λ] in
theorem coord_affine (l : ℝ) (i : Test K) (m : ℕ) (u : H) (n : ℕ) :
    coord C K z l⁻¹ i m u n = (l:ℂ) *
      (coord C K z 1 i m u n - coord C K z 0 i m u n) + coord C K z 0 i m u n := by
  unfold coord observedColumn
  rw [sample_affine,← Complex.coe_smul,map_add,map_smul,map_sub,
    inner_add_right,inner_smul_right,inner_sub_right]

#print axioms XuGap.Calibration.observedColumn
#print axioms XuGap.Calibration.coord
#print axioms XuGap.Calibration.value
#print axioms XuGap.Calibration.sensitivity
#print axioms XuGap.Calibration.coord_limit
#print axioms XuGap.Calibration.sensitivity_limit
#print axioms XuGap.Calibration.coord_affine

end XuGap.Calibration
