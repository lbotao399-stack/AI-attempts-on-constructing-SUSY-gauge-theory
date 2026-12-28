import LocalBounds.KernelProduct
import LocalBounds.TestColumns

/-!
The adjoint transfer has profile k ↦ conj(f(-k)).  This is needed
both for the even outer column and the two reflected inner variations.
-/
noncomputable section
open MeasureTheory Set Topology Filter Asymptotics
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
open UniformGradient Compose Displace.Terms
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4500

local notation "lo" => 𝓝[>] (0:ℝ)

open Continuum (Sector Motion Ops Generators Charges)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Continuum.Sector D} {m : Continuum.Motion s}
    {g : Continuum.Generators m} {φ : Continuum.Grading s} {e : ℝ}

def Compose.reflected (f : CompactTransfer) : CompactTransfer where
  f k := conj (f.f (-k))
  smooth := Complex.conjCLE.contDiff.comp (f.smooth.comp contDiff_neg)
  compact := (f.compact.comp_homeomorph (Homeomorph.neg Momentum)).comp_left
    (g := fun z : ℂ => conj z) (map_zero _)

theorem Compose.reflected_kernel (f : CompactTransfer) (x : Momentum) :
    inverseKernel (reflected f).test x = conj (inverseKernel f.test x) := by
  rw [inverse_formula,inverse_formula,← integral_conj]
  conv_lhs => rw [← integral_neg_eq_self]
  apply integral_congr_ae
  filter_upwards with k
  change invWave x (-k) * conj (f.f (- -k)) = _
  rw [neg_neg,map_mul,invWave,invWave,inner_neg_left,← Complex.exp_conj,
    map_mul,Complex.conj_ofReal,Complex.conj_I]
  simp [mul_neg]

theorem Compose.reflected_support (f : CompactTransfer) {k : Momentum}
    (hk : k ∈ tsupport (reflected f).f) : -k ∈ tsupport f.f := by
  have hs : Function.support (reflected f).f ⊆ (fun x => -x) ⁻¹' tsupport f.f := by
    intro x hx
    change -x ∈ tsupport f.f
    refine subset_closure (s := Function.support f.f) ?_
    intro he
    apply hx
    change conj (f.f (-x)) = 0
    rw [he,map_zero]
  exact closure_minimal hs (isClosed_tsupport _ |>.preimage continuous_neg) hk

theorem Compose.reflected_test (g : Generators m) (he : 0 < e) (f : CompactTransfer) (Y : Op H) :
    star (operatorTest m e f Y) = operatorTest m e (reflected f) (star Y) := by
  obtain ⟨_,h⟩ := (operatorOrbit m).raw_bound e Y
  have hi := offsetRead_integrable f _ 0 ((operatorOrbit m).raw_cont e Y) h
  change realAdjoint (offsetRead ((operatorOrbit m).raw e Y) 0 f) =
    offsetRead ((operatorOrbit m).raw e (star Y)) 0 (reflected f)
  unfold offsetRead
  rw [← realAdjoint.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards with x
  rw [reflected_kernel]
  change star (inverseKernel f.test x • (m.tr e).orbit Y _) =
    conj (inverseKernel f.test x) • (m.tr e).orbit (star Y) _
  rw [star_smul,tr_orbit_star g he]
  rfl

theorem Compose.reflected_cost (f : CompactTransfer) :
    kernelNorm (reflected f) = kernelNorm f := by
  simp only [kernelNorm,reflected_kernel,RCLike.norm_conj]

#print axioms XuGap.Compose.reflected_kernel
#print axioms XuGap.Compose.reflected_support
#print axioms XuGap.Compose.reflected_test
#print axioms XuGap.Compose.reflected_cost
end XuGap
