import Mathlib

namespace XuGap.MagneticNativeGap947

variable {E H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- No-Rellich comparison of finite lattice low subspaces to the actual
continuum zero kernel. A is the evaluated continuum differential on the
interpolated vectors I x. It is not asserted to be a bounded map on H,
or even defined on all H. The complement floor is required only for these
actual interpolated vectors. All remaining analytic estimates are explicit. -/
theorem interpolated_low_finrank_le
    (S : Submodule ℂ E) (K : Submodule ℂ H) [FiniteDimensional ℂ K]
    [CompleteSpace K]
    (I : E →ₗ[ℂ] H) (A : E → H)
    (c g δ : ℝ) (hg : 0 < g) (hsmall : δ < g*c)
    (hlower : ∀ x ∈ S, c*‖x‖ ≤ ‖I x‖)
    (hkin : ∀ x ∈ S, ‖A x‖ ≤ δ*‖x‖)
    (hgap : ∀ x ∈ S, I x ∈ Kᗮ → g*‖I x‖ ≤ ‖A x‖) :
    Module.finrank ℂ S ≤ Module.finrank ℂ K := by
  let J : S →ₗ[ℂ] K :=
    K.orthogonalProjection.toLinearMap.comp (I.comp S.subtype)
  have hinj : Function.Injective J := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    by_contra hn
    have hout : I (x : E) ∈ Kᗮ := by
      exact Submodule.orthogonalProjection_eq_zero_iff.mp
        (show K.orthogonalProjection (I (x:E)) = 0 from hx)
    have hl := hlower (x:E) x.property
    have hk := hkin (x:E) x.property
    have hh := hgap (x:E) x.property hout
    have hmul := mul_le_mul_of_nonneg_left hl hg.le
    have hnorm : 0 < ‖(x:E)‖ := by
      apply norm_pos_iff.mpr
      intro he
      exact hn (Subtype.ext he)
    nlinarith [mul_pos (sub_pos.mpr hsmall) hnorm]
  exact LinearMap.finrank_le_finrank_of_injective hinj

omit [NormedSpace ℂ E] [InnerProductSpace ℂ H] in
/-- Norm lower bound from the exact unitary-cell embedding J and its
quantitative local interpolation estimate I−J. -/
theorem norm_lower_of_close_isometric
    (I : E → H) (J : E → H) (x : E) (ε : ℝ)
    (hJ : ‖J x‖ = ‖x‖) (hclose : ‖I x-J x‖ ≤ ε*‖x‖) :
    (1-ε)*‖x‖ ≤ ‖I x‖ := by
  have hh := norm_add_le (J x-I x) (I x)
  rw [sub_add_cancel,hJ,norm_sub_rev] at hh
  nlinarith

/-- Actual high-frequency interpolation-to-kernel bridge. N is the literal
rescaling factor 2n at a fine lattice, α the low lattice D-bound, M the
upper norm of I_n, η the differential comparison error, ε the distance
from the unitary step embedding. A is D_c I_n on its true smooth domain.
With K=ker D_c of dimension four and g its complement gap, this gives the
upper count for every finite lattice low subspace, provided the exact
analytic estimates hold. No compactness extraction or minmax principle. -/
theorem native_low_finrank_le
    (S : Submodule ℂ E) (K : Submodule ℂ H) [FiniteDimensional ℂ K]
    [CompleteSpace K]
    (I : E →ₗ[ℂ] H) (J : E → H) (L : E → E) (A : E → H)
    (N α M η ε g : ℝ)
    (hN : 0 ≤ N) (hM : 0 ≤ M) (hg : 0 < g)
    (hJ : ∀ x, ‖J x‖ = ‖x‖)
    (hclose : ∀ x ∈ S, ‖I x-J x‖ ≤ ε*‖x‖)
    (hI : ∀ x, ‖I x‖ ≤ M*‖x‖)
    (hL : ∀ x ∈ S, ‖L x‖ ≤ α*‖x‖)
    (hinter : ∀ x ∈ S, ‖A x-N • I (L x)‖ ≤ η*‖x‖)
    (hgap : ∀ x ∈ S, I x ∈ Kᗮ → g*‖I x‖ ≤ ‖A x‖)
    (hsmall : η+N*M*α < g*(1-ε)) :
    Module.finrank ℂ S ≤ Module.finrank ℂ K := by
  apply interpolated_low_finrank_le S K I A (1-ε) g (η+N*M*α)
    hg hsmall
  · intro x hx
    exact norm_lower_of_close_isometric I J x ε (hJ x) (hclose x hx)
  · intro x hx
    have hh := norm_add_le (A x - N • I (L x)) (N • I (L x))
    rw [sub_add_cancel,norm_smul,Real.norm_eq_abs,abs_of_nonneg hN] at hh
    have hM' := mul_le_mul_of_nonneg_left (hL x hx) hM
    have hN' := mul_le_mul_of_nonneg_left (le_trans (hI (L x)) hM') hN
    nlinarith [hinter x hx]
  · exact hgap

end XuGap.MagneticNativeGap947

#print axioms XuGap.MagneticNativeGap947.interpolated_low_finrank_le
#print axioms XuGap.MagneticNativeGap947.norm_lower_of_close_isometric
#print axioms XuGap.MagneticNativeGap947.native_low_finrank_le
