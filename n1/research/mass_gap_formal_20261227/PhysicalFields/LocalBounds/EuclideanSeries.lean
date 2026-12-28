import LocalBounds.EuclideanParts
import LocalBounds.EuclideanFinite
/-! Powers of the radius have a finite limit. Each derivative
is transferred onto a field by the ordinary separated identity.
This never multiplies a Wilson remainder by an inverse radius. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {V I : Type} [AddCommGroup V] [Module ℂ V]
    {R : RotationFields V} {A : SL2 →* (V ≃ₗ[ℂ] V)}
    {L : shellReadings euAnnulus V I} {P : Separated I V} {move : I → I} {κ : ℂ}

theorem Compose.eu_seed_value (n k : ℕ) (g : euAnnulus) :
    euProfile n (euGenerator (k+1) g []) = (euRadius n:ℂ)^k • g := by
  apply Subtype.ext
  change (((euRadius n:ℂ)^(k+1) * (euRadius n:ℂ)⁻¹) • g.val) = (euRadius n:ℂ)^k • g.val
  rw [pow_succ,mul_assoc,mul_inv_cancel₀ (eu_scale_ne n),mul_one]

theorem Compose.eu_generator_series (parts : euParts R L) (series : shellSeries P L)
    (k : ℕ) (g : euAnnulus) (w : List euIndex) (x O : V) :
    finiteShell P (fun n j => euRead L n (euGenerator (k+1) g w) x O j) := by
  induction w generalizing x with
  | nil =>
    have t : Tendsto (fun n => (euRadius n:ℂ)) atTop (𝓝 (0:ℂ)) := by
      simpa using (Complex.continuous_ofReal.tendsto 0).comp eu_radius_limit
    have e := finite_shell_scale ((finite_shell_series _ _).mp series g x O) (t.pow k)
    simpa only [euRead,LinearMap.comp_apply,eu_seed_value,map_smul,LinearMap.smul_apply,
      Pi.smul_apply,smul_eq_mul] using e
  | cons i w ih =>
    refine finite_shell_congr
      (finite_shell_scale (ih (euFieldD R i x)) (tendsto_const_nhds (x:=(-1:ℂ)))) ?_
    intro j
    filter_upwards [eu_parts_at parts i (euGenerator (k+1) g w) x O j] with n hn
    change -1 * euRead L n (euGenerator (k+1) g w) (euFieldD R i x) O j =
      euRead L n (euTestD i (euGenerator (k+1) g w)) x O j
    rw [neg_one_mul,hn,neg_neg]

#print axioms XuGap.Compose.eu_seed_value
#print axioms XuGap.Compose.eu_generator_series
end XuGap
