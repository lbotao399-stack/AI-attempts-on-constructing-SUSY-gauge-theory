import XuGap.HighDerivative
import XuGap.SpinRay

/-!
# Compact test multipliers for the spin symbol and the two poles
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

theorem spinSymbol_smooth (u z : WeylPair) :
    ContDiff ℝ ∞ (fun k => spinSymbol k u z) := by
  have h (i : Fin 4) : ContDiff ℝ ∞ (fun k : Momentum => (k i : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => ℝ) i).contDiff
  unfold spinSymbol
  have b := (contDiff_const (c := Complex.I)).mul (h 2)
  exact (contDiff_const.mul ((((h 0).add (h 3)).mul contDiff_const).add
    (((h 1).sub b).mul contDiff_const))).add (contDiff_const.mul
      ((((h 1).add b).mul contDiff_const).add (((h 0).sub (h 3)).mul contDiff_const)))

def CompactTransfer.symbol (χ : CompactTransfer) (u z : WeylPair) : CompactTransfer where
  f k := χ.f k * spinSymbol k u z
  smooth := χ.smooth.mul (spinSymbol_smooth u z)
  compact := χ.compact.mul_right

theorem CompactTransfer.symbol_support (χ : CompactTransfer) (u z : WeylPair) :
    tsupport (χ.symbol u z).f ⊆ tsupport χ.f := tsupport_mul_subset_left

theorem CompactTransfer.symbol_ray (χ : CompactTransfer) (u : WeylPair) :
    (χ.symbol u (conj u)).test = (χ.directional (spinRay u)).test := by
  apply SchwartzMap.ext
  intro k
  change χ.f k * spinSymbol k u (conj u) = χ.f k * (↑⟪k,spinRay u⟫_ℝ : ℂ)
  rw [spinRay_pair]

theorem CompactTransfer.symbol_swap (χ : CompactTransfer) (u v z x : WeylPair) :
    ((χ.symbol u z).symbol v x).test = ((χ.symbol v x).symbol u z).test := by
  apply SchwartzMap.ext
  intro k
  exact mul_right_comm (χ.f k) (spinSymbol k u z) (spinSymbol k v x)

def CompactTransfer.spinTest (χ : CompactTransfer) :
    WeylPair →ₗ[ℂ] WeylPair →ₗ[ℂ] 𝓢(Momentum,ℂ) where
  toFun u :=
    { toFun := fun z => (χ.symbol u z).test
      map_add' := by
        intro z w
        apply SchwartzMap.ext
        intro k
        change χ.f k * spinSymbol k u (z + w) =
          χ.f k * spinSymbol k u z + χ.f k * spinSymbol k u w
        simp only [spinSymbol,Pi.add_apply]
        ring
      map_smul' := by
        intro c z
        apply SchwartzMap.ext
        intro k
        change χ.f k * spinSymbol k u (c • z) = c * (χ.f k * spinSymbol k u z)
        simp only [spinSymbol,Pi.smul_apply,smul_eq_mul]
        ring }
  map_add' := by
    intro u v
    apply LinearMap.ext
    intro z
    apply SchwartzMap.ext
    intro k
    change χ.f k * spinSymbol k (u + v) z =
      χ.f k * spinSymbol k u z + χ.f k * spinSymbol k v z
    simp only [spinSymbol,Pi.add_apply]
    ring
  map_smul' := by
    intro c u
    apply LinearMap.ext
    intro z
    apply SchwartzMap.ext
    intro k
    change χ.f k * spinSymbol k (c • u) z = c * (χ.f k * spinSymbol k u z)
    simp only [spinSymbol,Pi.smul_apply,smul_eq_mul]
    ring

def CompactTransfer.pole (χ : CompactTransfer) (u : WeylPair)
    (h : ∀ k ∈ tsupport χ.f, ⟪k,spinRay u⟫_ℝ ≠ 0) : CompactTransfer where
  f k := χ.f k * (↑⟪k,spinRay u⟫_ℝ : ℂ)⁻¹
  compact := χ.compact.mul_right
  smooth := by
    let p := innerSL ℝ (spinRay u)
    have e (k : Momentum) : p k = ⟪k,spinRay u⟫_ℝ := real_inner_comm k (spinRay u)
    have hn : ∀ k ∈ tsupport χ.f, p k ≠ 0 := fun k hk => (e k).symm ▸ h k hk
    simpa only [e] using patch_reciprocal χ.smooth p hn

theorem CompactTransfer.pole_support (χ : CompactTransfer) (u : WeylPair)
    (h : ∀ k ∈ tsupport χ.f, ⟪k,spinRay u⟫_ℝ ≠ 0) :
    tsupport (χ.pole u h).f ⊆ tsupport χ.f := tsupport_mul_subset_left

theorem CompactTransfer.pole_cancel (χ : CompactTransfer) (u : WeylPair)
    (h : ∀ k ∈ tsupport χ.f, ⟪k,spinRay u⟫_ℝ ≠ 0) :
    ((χ.pole u h).symbol u (conj u)).test = χ.test := by
  rw [CompactTransfer.symbol_ray]
  apply SchwartzMap.ext
  intro k
  change χ.f k * (↑⟪k,spinRay u⟫_ℝ : ℂ)⁻¹ * ↑⟪k,spinRay u⟫_ℝ = χ.f k
  by_cases e : χ.f k = 0
  · simp only [e,zero_mul]
  exact inv_mul_cancel_right₀ (Complex.ofReal_ne_zero.mpr (h k (subset_closure e))) _

end XuGap
