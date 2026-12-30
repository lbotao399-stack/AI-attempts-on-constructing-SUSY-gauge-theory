import SelectedSector.LaplaceRead
import XuGap.SpectralCoordinates
import XuGap.BoostOrbitLaw

/-! Both sides of a bounded heat matrix have independent nonnegative
Euclidean waiting times. The minus sign acts on the parameter of the
right phase. Left and right need not represent an adjoint pair at
finite polynomial order. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open NativeSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : JointSpectrum H)

theorem laplace_vary (t : ℝ) {f : ℕ → H} {v : H} (hf : Tendsto f atTop (𝓝 v)) :
    Tendsto (fun n => laplaceMove S t n (f n)) atTop (𝓝 (S.move (t • axis 0) v)) := by
  have h := (tendsto_iff_norm_sub_tendsto_zero.mp hf).const_mul 4
  rw [mul_zero] at h
  have ht := h.add (tendsto_iff_norm_sub_tendsto_zero.mp (laplace_strong S t v))
  rw [zero_add] at ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  refine (norm_sub_le_norm_sub_add_norm_sub _ (laplaceMove S t n v) _).trans ?_
  rw [←map_sub]
  exact add_le_add ((laplaceMove S t n).le_of_opNorm_le (laplace_cost S t n) _) le_rfl

def laplaceTransport (x : FourMomentum) (A : H →L[ℂ] H) (n : ℕ) : H →L[ℂ] H :=
  laplaceMove S x.1 n * S.transport (spaceVector x.2) A * laplaceMove S (-x.1) n

theorem joint_axis (x : FourMomentum) :
    jointVector x = x.1 • axis 0 + spaceVector x.2 := by
  have h : x = x.1 • coordinateAxis 0 + (0,x.2) := by
    ext i <;> simp [coordinateAxis]
  conv_lhs => rw [h]
  rw [map_add,map_smul]
  rfl

theorem laplace_transport_limit (x : FourMomentum) (A : H →L[ℂ] H)
    {f : ℕ → H} {v : H} (hf : Tendsto f atTop (𝓝 v)) :
    Tendsto (fun n => laplaceTransport S x A n (f n)) atTop
      (𝓝 (S.transport (jointVector x) A v)) := by
  rw [joint_axis,S.transport_add,S.transport_apply,←neg_smul]
  exact laplace_vary S x.1 ((S.transport (spaceVector x.2) A).continuous.continuousAt.tendsto.comp
    (laplace_vary S (-x.1) hf))

#print axioms XuGap.SelectedSector.laplace_vary
#print axioms XuGap.SelectedSector.laplaceTransport
#print axioms XuGap.SelectedSector.joint_axis
#print axioms XuGap.SelectedSector.laplace_transport_limit
end XuGap.SelectedSector
