import YM.Hilbert.Kolmogorov
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-! Schedule Translations (8)–(10): a finite scalar subset correction
acts on halfwords by a congruence, not a perturbative positivity bound.
The Fourier/source identity and support-preserving subset map are inputs. -/
noncomputable section
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix
namespace Step18Prep
open YM.Analysis

def correctedKernel {X : Type} (K : X → X → ℂ) (A : X → X →₀ ℂ) :
    X → X → ℂ := fun x y =>
  (A x).sum fun u c => (A y).sum fun v d => star c * K u v * d

theorem correction_inner {X : Type} {K : X → X → ℂ}
    (S : YM.Kernel.Gram K) (A : X → X →₀ ℂ) (x y : X) :
    inner ℂ (S.stems (A x)) (S.stems (A y)) = correctedKernel K A x y := by
  classical
  simp only [YM.Kernel.Gram.stems, Finsupp.linearCombination_apply,
    Finsupp.sum_inner, Finsupp.inner_sum, inner_smul_left, inner_smul_right,
    S.measure, correctedKernel, Complex.star_def]
  simp_rw [Finsupp.mul_sum]
  rw [Finsupp.sum_comm]
  apply Finsupp.sum_congr
  intro u hu
  apply Finsupp.sum_congr
  intro v hv
  ring

theorem scalarCorrectedKernel {X : Type} {K : X → X → ℂ}
    (h : NNKernel K) (A : X → X →₀ ℂ) :
    NNKernel (correctedKernel K A) := by
  intro m w
  obtain ⟨G⟩ := YM.Kernel.host h
  have hg := Matrix.posSemidef_gram ℂ (fun i : Fin m => G.stems (A (w i)))
  have he : (Matrix.gram ℂ fun i : Fin m => G.stems (A (w i))) =
      Matrix.of (fun i l => correctedKernel K A (w i) (w l)) := by
    ext i l
    rw [Matrix.gram_apply, correction_inner]
    rfl
  rw [he] at hg
  exact hg

/-- The actual scalar-subset identity (9) and the plane-translation
identity (10) transport the PSD result. Neither is asserted abstractly
for a hierarchy that does not obey these identities. -/
theorem allPlanesCorrected {X Y : Type} {K : X → X → ℂ}
    (h : NNKernel K) (A : X → X →₀ ℂ) (q : Y → X)
    (L : Y → Y → ℂ)
    (hidentity : ∀ x y, L x y = correctedKernel K A (q x) (q y)) :
    NNKernel L := by
  have he : L = (fun x y => correctedKernel K A (q x) (q y)) := by
    funext x y
    exact hidentity x y
  rw [he]
  exact (scalarCorrectedKernel h A).titled q

#print axioms correction_inner
#print axioms scalarCorrectedKernel
#print axioms allPlanesCorrected
end Step18Prep
