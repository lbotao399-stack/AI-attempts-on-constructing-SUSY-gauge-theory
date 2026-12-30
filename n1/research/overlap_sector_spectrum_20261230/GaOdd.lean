import GaAlgebra
import GaValues

/-!
# All mixed odd moments vanish under the charge-two sign
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorSymmetry
variable {T : Theory}

variable {M : Submodule ℂ T.L} {γ : T.L → T.L}
    {G : T.H ≃ₗᵢ[ℂ] T.H} {B : T.H →L[ℂ] T.H}

theorem powers (e : act T G B = -B) (n : ℕ) :
    act T G (B ^ n) = ((-1 : ℂ) ^ n) • (B ^ n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero,one_smul,act_one]
  | succ n ih =>
    rw [pow_succ,pow_succ,act_mul,ih,e,smul_mul_assoc,mul_neg,mul_smul,neg_one_smul,smul_neg]

theorem eigenvector (m : Implements T M γ G) (e : act T G B = -B) (n : ℕ) :
    G ((B ^ n) T.Ω) = ((-1 : ℂ) ^ n) • (B ^ n) T.Ω := by
  rw [← conjugate T G (B ^ n),vacuum_fixed m,powers e,ContinuousLinearMap.smul_apply]

theorem orthogonal (m : Implements T M γ G) (e : act T G B = -B)
    (i j : ℕ) (k : Odd (i+j)) : ⟪(B ^ i) T.Ω,(B ^ j) T.Ω⟫_ℂ = 0 := by
  have r := G.inner_map_map ((B ^ i) T.Ω) ((B ^ j) T.Ω)
  rw [eigenvector m e,eigenvector m e,inner_smul_left,inner_smul_right,map_pow,map_neg,map_one,
    ← mul_assoc,← pow_add,k.neg_one_pow,neg_one_mul] at r
  exact (mul_eq_zero.mp ((two_mul _).trans (neg_eq_iff_add_eq_zero.mp r))).resolve_left (by norm_num)

theorem odd_moments : OddClaim := by
  intro T M γ s h a e G m E p z q
  have k := covariance s h _ m _ p _ q _ a
  rw [e,map_neg] at k
  refine ⟨k,powers k,fun n j => ?_,orthogonal m k⟩
  simpa only [pow_zero,ContinuousLinearMap.one_apply] using
    orthogonal m k 0 n (by simpa only [zero_add] using j)

#print axioms SectorSymmetry.powers
#print axioms SectorSymmetry.eigenvector
#print axioms SectorSymmetry.orthogonal
#print axioms SectorSymmetry.odd_moments
end SectorSymmetry
