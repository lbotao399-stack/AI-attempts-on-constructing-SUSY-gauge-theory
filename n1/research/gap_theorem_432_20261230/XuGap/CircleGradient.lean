import XuGap.PolarBasis
import XuGap.SpinTests

/-!
# Reading a circle's primitive at the two common poles

The primitive may depend on the spatial separation. Its linearity
in the dotted spinor is the only algebraic requirement.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    {A : 𝓢(Momentum,ℂ) →ₗ[ℂ] SpinForm Y}

def CircleGradient (A : 𝓢(Momentum,ℂ) →ₗ[ℂ] SpinForm Y) (w : Momentum) : Prop :=
  ∃ G : WeylPair →ₗ[ℂ] 𝓢(Momentum,ℂ) → Y, ∀ u : WeylPair, u ≠ 0 →
    ⟪w,spinRay u⟫_ℝ = 0 → ∀ χ : CompactTransfer,
    (∀ k ∈ tsupport χ.f, ⟪k,spinRay u⟫_ℝ ≠ 0) →
    onRay (A χ.test) u = G (conj u) (χ.symbol u (conj u)).test

def sampleRead (v : WeylPair) : SpinForm Y →ₗ[ℂ] Y where
  toFun A := onRay A v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def poleForm (A : 𝓢(Momentum,ℂ) →ₗ[ℂ] SpinForm Y)
    (v : WeylPair) (φ : WeylPair →ₗ[ℂ] ℂ) (d : CompactTransfer) : SpinForm Y :=
  (d.spinTest.compr₂ ((sampleRead v).comp A)).compr₂ (LinearMap.smulRightₗ φ)

theorem poleForm_apply (v : WeylPair) (φ : WeylPair →ₗ[ℂ] ℂ)
    (d : CompactTransfer) (u z x : WeylPair) :
    poleForm A v φ d u z x = φ x • onRay (A (d.symbol u z).test) v := rfl

variable {w : Momentum} {z : ℂ} {χ : CompactTransfer}
    {G : WeylPair →ₗ[ℂ] 𝓢(Momentum,ℂ) → Y}

theorem read_pole {p : WeylPair} (hp : p ≠ 0) (hw : ⟪w,spinRay p⟫_ℝ = 0)
    (h : ∀ k ∈ tsupport χ.f, ⟪k,spinRay p⟫_ℝ ≠ 0)
    (g : ∀ u : WeylPair, u ≠ 0 → ⟪w,spinRay u⟫_ℝ = 0 → ∀ d : CompactTransfer,
      (∀ k ∈ tsupport d.f, ⟪k,spinRay u⟫_ℝ ≠ 0) →
      onRay (A d.test) u = G (conj u) (d.symbol u (conj u)).test)
    (u x : WeylPair) :
    onRay (A ((χ.pole p h).symbol u x).test) p = G (conj p) (χ.symbol u x).test := by
  rw [g p hp hw _ (fun k hk =>
    h k (χ.pole_support _ h (((χ.pole p h).symbol_support u x) hk))),
    CompactTransfer.symbol_swap]
  have e : (((χ.pole p h).symbol p (conj p)).symbol u x).test = (χ.symbol u x).test := by
    apply SchwartzMap.ext
    intro k
    exact congrArg (fun f : 𝓢(Momentum,ℂ) => f k * spinSymbol k u x) (χ.pole_cancel p h)
  rw [e]

def polarForm (A : 𝓢(Momentum,ℂ) →ₗ[ℂ] SpinForm Y) (z : ℂ)
    (d e : CompactTransfer) :=
  poleForm A (spinLine z) (poleLeft z) d + poleForm A (spinOther z) (poleRight z) e

theorem spinLine_ne (z : ℂ) : spinLine z ≠ 0 := fun h =>
  one_ne_zero (show (1:ℂ) = 0 from congrFun h 0)

theorem spinOther_ne (z : ℂ) : spinOther z ≠ 0 := fun h =>
  one_ne_zero (show (1:ℂ) = 0 from congrFun h 1)

theorem circleSpin_ne (z a : ℂ) : circleSpin z a ≠ 0 := by
  intro h
  have e := congrArg (fun x : WeylPair => poleLeft z (conj x)) h
  simp only [conjugate_circle,map_add,map_smul,(pole_components z).1,
    (pole_components z).2.2.1,smul_zero,add_zero,map_zero] at e
  exact one_ne_zero e

theorem CircleGradient.interpolates (d : CircleGradient A w)
    (hw : ⟪w,spinRay (spinLine z)⟫_ℝ = 0) (hv : ⟪w,spinRay (spinOther z)⟫_ℝ = 0)
    (hn : ∀ k ∈ tsupport χ.f, ⟪k,spinRay (spinLine z)⟫_ℝ ≠ 0)
    (hs : ∀ k ∈ tsupport χ.f, ⟪k,spinRay (spinOther z)⟫_ℝ ≠ 0)
    {u : WeylPair} (hu : u ≠ 0) (he : ⟪w,spinRay u⟫_ℝ = 0)
    (h : ∀ k ∈ tsupport χ.f, ⟪k,spinRay u⟫_ℝ ≠ 0) :
    onRay (A χ.test - polarForm A z (χ.pole _ hn) (χ.pole _ hs)) u = 0 := by
  obtain ⟨G,g⟩ := d
  change onRay (A χ.test) u -
    (poleForm A _ _ _ u (conj u) (conj u) + poleForm A _ _ _ u (conj u) (conj u)) = 0
  rw [poleForm_apply,poleForm_apply,g u hu he χ h,read_pole (spinLine_ne z) hw hn g,
    read_pole (spinOther_ne z) hv hs g]
  have e := congrArg (fun y : WeylPair => G y (χ.symbol u (conj u)).test)
    (pole_coordinates z (conj u))
  simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply] at e
  exact sub_eq_zero.mpr e.symm

end XuGap
