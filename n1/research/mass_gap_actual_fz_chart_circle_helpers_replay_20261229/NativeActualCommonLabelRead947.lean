import XuGap.NativeActualCommonFieldEquiv947
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

noncomputable section
namespace XuGap
variable {H V W τ ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {S : Superalgebra D}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Extend the actual original common label map linearly on the raw
finite span. Surjectivity is precisely the original complete roster. -/
def actualCommonLabelMap (L : ι → W) : (ι →₀ ℂ) →ₗ[ℂ] W :=
  Finsupp.linearCombination ℂ L

theorem actualCommonLabelMap_surjective (L : ι → W)
    (h : Submodule.span ℂ (Set.range L) = ⊤) :
    Function.Surjective (actualCommonLabelMap L) := by
  apply LinearMap.range_eq_top.mp
  change LinearMap.range (Finsupp.linearCombination ℂ L) = ⊤
  rw [Finsupp.range_linearCombination,h]

theorem actualCommonLabelMap_read {X : Type*} [AddCommGroup X] [Module ℂ X]
    (L : ι → W) (R : W →ₗ[ℂ] X) (K : (ι →₀ ℂ) →ₗ[ℂ] X)
    (h : ∀ i, R (L i) = K (Finsupp.single i 1)) (v : ι →₀ ℂ) :
    R (actualCommonLabelMap L v) = K v := by
  have e : R.comp (actualCommonLabelMap L) = K := by
    apply Finsupp.lhom_ext
    intro i c
    have hsingle : Finsupp.single i c = c • Finsupp.single i (1 : ℂ) := by
      ext j
      by_cases e : i = j <;> simp [e]
    rw [hsingle,map_smul,map_smul,LinearMap.comp_apply,actualCommonLabelMap,
      Finsupp.linearCombination_single,one_smul,h]
  exact congrArg (fun f : (ι →₀ ℂ) →ₗ[ℂ] X => f v) e

variable (A : ActualRawPointMultiplet S V τ) (p : V →ₗ[ℂ] W)
  (R : τ → Bool → W →ₗ[ℂ] Module.End ℂ D)
  (hread : ∀ f t v, R f t (p v) = A.smear f t v)
  (detect : ∀ w, (∀ f t, R f t w = 0) → w = 0)

include detect in
theorem ActualRawPointMultiplet.commonDetector_eq (x y : W)
    (h : ∀ f t, R f t x = R f t y) : x = y := by
  apply sub_eq_zero.mp
  apply detect
  intro f t
  rw [map_sub,h f t,sub_self]

/- Exact actual tested Ward identities and the common detector force
the raw charge read to intertwine; no separate fitted common map. -/
include hread detect in
theorem ActualRawPointMultiplet.commonRead_Q
    (Q : Fin 2 → Module.End ℂ W)
    (hQ : ∀ f t i w, R f t (Q i w) = S.undotted i (!t) (R f (!t) w))
    (i : Fin 2) (v : V) : p (A.Q i v) = Q i (p v) := by
  apply ActualRawPointMultiplet.commonDetector_eq R detect
  intro f t
  rw [hread,A.hQ,hQ,hread]

include hread detect in
theorem ActualRawPointMultiplet.commonRead_bar
    (Q : Fin 2 → Module.End ℂ W)
    (hQ : ∀ f t i w, R f t (Q i w) = S.dotted i (!t) (R f (!t) w))
    (i : Fin 2) (v : V) : p (A.bar i v) = Q i (p v) := by
  apply ActualRawPointMultiplet.commonDetector_eq R detect
  intro f t
  rw [hread,A.hbar,hQ,hread]

include hread detect in
theorem ActualRawPointMultiplet.commonRead_deriv
    (Q : Fin 2 → Fin 2 → Module.End ℂ W)
    (hQ : ∀ f t i j w, R f t (Q i j w) = S.deriv i j (R f t w))
    (i j : Fin 2) (v : V) : p (A.deriv i j v) = Q i j (p v) := by
  apply ActualRawPointMultiplet.commonDetector_eq R detect
  intro f t
  rw [hread,A.hd,hQ,hread]

include hread detect in
theorem ActualRawPointMultiplet.commonRead_anchor (x : V) (w : W)
    (h : ∀ f t, R f t w = A.smear f t x) : p x = w := by
  apply ActualRawPointMultiplet.commonDetector_eq R detect
  intro f t
  rw [hread,h]

#print axioms XuGap.actualCommonLabelMap_surjective
#print axioms XuGap.actualCommonLabelMap_read
#print axioms XuGap.ActualRawPointMultiplet.commonDetector_eq
#print axioms XuGap.ActualRawPointMultiplet.commonRead_Q
#print axioms XuGap.ActualRawPointMultiplet.commonRead_bar
#print axioms XuGap.ActualRawPointMultiplet.commonRead_deriv
#print axioms XuGap.ActualRawPointMultiplet.commonRead_anchor
end XuGap
