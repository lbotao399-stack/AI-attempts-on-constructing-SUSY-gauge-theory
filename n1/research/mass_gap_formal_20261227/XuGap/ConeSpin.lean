import XuGap.ConeLift

/-!
# The spin cover gives both independent null translations in the stabilizer
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {G : Type*} [Group G] [MeasurableSpace G]
    {μ : Measure Momentum} {s : Momentum → WeylPair × WeylPair → ℝ}
    {a : SpectralOrbit G μ s}

/-- Covariance of the momentum pairing and availability of the proper spin group.
The momentum action is contragredient to the two test slots. -/
structure SpinCover (a : SpectralOrbit G μ s) : Prop where
  covers : ∀ M, unitSpin M → ∃ g, ∀ u z, a.row g (u,z) = (M u,dottedMap M z)
  one : ∀ v, a.row 1 v = v
  symbol : ∀ g k v, momentumPair (a.act g k) (a.row g v).1 (a.row g v).2 =
    momentumPair k v.1 v.2

variable (b : SpinCover a) {k : Momentum}

include b in
theorem SpinCover.fix {g : G}
    (e : ∀ u z, momentumPair k (a.row g (u,z)).1 (a.row g (u,z)).2 = momentumPair k u z) :
    a.act g k = k := by
  apply momentumPair_ext
  intro u z
  let v := a.row g⁻¹ (u,z)
  have h : a.row g v = (u,z) := by rw [← a.row_mul,mul_inv_cancel,b.one]
  have t := (b.symbol g k v).trans (e v.1 v.2).symm
  rw [Prod.mk.eta,h] at t
  exact t

include b in
theorem SpinCover.null_rotation (hk : massPolynomial k = 0) (w : WeylPair) (t : ℂ) :
    ∃ g, a.act g k = k ∧ ∀ u z,
      a.row g (u,z) = (u + (t • shear k w) u, z + (conj t • dottedMap (shear k w)) z) := by
  obtain ⟨g,hg⟩ := b.covers _ (shear_unit t k w)
  refine ⟨g,b.fix (fun u z => ?_),fun u z => ?_⟩
  · rw [hg]
    exact shear_stable hk t w u z
  rw [hg,dottedMap_add_one,dottedMap_smul]
  rfl

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

def axialWeight (J : Momentum → WeylPair →ₗ[ℂ] WeylPair →ₗ[ℂ] Y)
    (p : Momentum) (v : WeylPair × WeylPair) := ‖J p v.1 v.2‖^2

theorem shear_separate {J : WeylPair →ₗ[ℂ] WeylPair →ₗ[ℂ] Y}
    {A : Module.End ℂ WeylPair} (ha : ∀ u, A (A u) = 0)
    (h : ∀ t : ℂ, ∃ c : ℝ, 0 < c ∧ ∀ u z,
      ‖J (u + (t • A) u) (z + (conj t • dottedMap A) z)‖^2 = c * ‖J u z‖^2)
    (u z : WeylPair) : J (A u) z = 0 ∧ J u (dottedMap A z) = 0 := by
  have ea (t : ℂ) (v : WeylPair) : (t • A) ((t • A) v) = 0 := by
    simp [ha]
  have eb (t : ℂ) (v : WeylPair) : (t • dottedMap A) ((t • dottedMap A) v) = 0 := by
    simp [dottedMap_square ha]
  have g (t : ℂ) : t • J (A u) z + conj t • J u (dottedMap A z) = 0 := by
    obtain ⟨c,_,hc⟩ := h t
    simpa only [LinearMap.smul_apply,map_smul] using
      shear_difference (ea t) (eb (conj t)) hc u z
  have f : J (A u) z + J u (dottedMap A z) = 0 := by simpa using g 1
  have i : Complex.I • (J (A u) z - J u (dottedMap A z)) = 0 := by
    simpa only [Complex.conj_I,neg_smul,smul_add,smul_neg,sub_eq_add_neg] using g Complex.I
  have r := (smul_eq_zero.mp i).resolve_left Complex.I_ne_zero
  constructor
  · linear_combination (norm := module) (1/2:ℂ) • f + (1/2:ℂ) • r
  linear_combination (norm := module) (1/2:ℂ) • f - (1/2:ℂ) • r

#print axioms XuGap.SpinCover.fix
#print axioms XuGap.SpinCover.null_rotation
#print axioms XuGap.shear_separate

end XuGap
