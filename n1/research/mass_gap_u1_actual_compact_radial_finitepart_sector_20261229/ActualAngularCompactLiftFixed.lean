import XuGap.ActualAngularCompactGenerator
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.Module
noncomputable section
open scoped InnerProductSpace
namespace XuGap
variable {Ω A B:Type*} [MeasurableSpace Ω]
 [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
 [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
 (D:AngularExpansion Ω A B)
 (U:ℝ→B≃ₗᵢ[ℂ]B) (J:B→L[ℂ]B) (h0:∀ b,U 0 b=b)
 (hD:∀ b,HasDerivAt (fun t=>U t b) (J b) 0)
 (T:ℝ→A≃ₗᵢ[ℂ]A) (K:A→L[ℂ]A)
 (hT:∀ a,HasDerivAt (fun t=>T t a) (K a) 0)
 (hInter:∀ t b,D.d (U t b)=T t (D.d b))
 (w:Ω) (hfixed:∀ t,T t (D.ev w)=D.ev w)
include h0 hD hT hInter hfixed in
theorem actualAngularCompactLift_generator:J (D.lift w)=0:=by
  let d:B→L[ℂ]A:=LinearMap.toContinuousLinearMap D.d
  have hI (b:B):D.d (J b)=K (D.d b):=
    actualCompactGenerator_intertwines U J hD T K hT d hInter b
  have hK:K (D.ev w)=0:=actualCompactGenerator_fixed T K hT _ hfixed
  have hker:J (D.lift w)∈LinearMap.ker D.d:=by
    rw [LinearMap.mem_ker,hI,D.evaluation,hK]
  have hperp:J (D.lift w)∈(LinearMap.ker D.d)ᗮ:=by
    rw [Submodule.mem_orthogonal]
    intro b hb
    have hJb:J b∈LinearMap.ker D.d:=by
      rw [LinearMap.mem_ker,hI,LinearMap.mem_ker.mp hb,map_zero]
    have hzero:=((LinearMap.ker D.d).mem_orthogonal _).mp (D.perp w) (J b) hJb
    have hs:=actualCompactGenerator_skew U J h0 hD b (D.lift w)
    rwa [hzero,add_zero] at hs
  exact (Submodule.disjoint_def.mp (LinearMap.ker D.d).orthogonal_disjoint) _ hker hperp
set_option maxHeartbeats 1500000 in
include h0 hD hT hInter hfixed in
theorem actualAngularCompactLift_boost (c:ℂ):
    letI:=FiniteDimensional.complete ℂ B
    (NormedSpace.exp ℂ (c • J)) (D.lift w)=D.lift w:=by
  letI:=FiniteDimensional.complete ℂ B
  have hJ:=actualAngularCompactLift_generator D U J h0 hD T K hT hInter w hfixed
  have hpow (n:ℕ):((c • J)^n) (D.lift w)=if n=0 then D.lift w else 0:=by
    cases n with
    | zero=>simp
    | succ n=>simp [pow_succ,ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply,hJ]
  have hs:HasSum (fun n:ℕ=>((n.factorial:ℂ)⁻¹ • (c • J)^n) (D.lift w))
      ((NormedSpace.exp ℂ (c • J)) (D.lift w)):=
    (ContinuousLinearMap.apply ℂ B (D.lift w)).hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) (c • J))
  simp only [ContinuousLinearMap.smul_apply,hpow] at hs
  have hf:(fun n:ℕ=>(n.factorial:ℂ)⁻¹ • (if n=0 then D.lift w else 0))=
      fun n=>if n=0 then D.lift w else 0:=by funext n;by_cases hn:n=0 <;> simp [hn]
  rw [hf] at hs
  exact hs.unique (hasSum_ite_eq 0 (D.lift w))
#print axioms XuGap.actualAngularCompactLift_generator
#print axioms XuGap.actualAngularCompactLift_boost
end XuGap
