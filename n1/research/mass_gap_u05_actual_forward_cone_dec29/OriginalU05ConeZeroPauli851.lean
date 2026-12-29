import XuGap.OriginalU05ConePhysicalHeatBand851
import XuGap.OriginalU05ConeMomentRecursion851
open Set Filter MeasureTheory Polynomial
namespace XuGap.NativeSchwartz
theorem originalU05ConeZeroPauli851 {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (E p : X → ℝ) (hEm : Measurable E)
    (hEn : ∀ x, 0 ≤ E x)
    (hI : ∀ s t : ℝ, Integrable (fun x => (E x+s*p x)*(1+t*p x)^2) μ)
    (hMom : Integrable (fun x => p x^2) (μ.restrict {x | E x=0}))
    (hPoly : ∀ (s t : ℝ), (s=1 ∨ s= -1) → (t=1 ∨ t= -1) →
      ∀ P : ℝ[X], 0 ≤ ∫ x, (E x+s*p x)*(1+t*p x)^2*(P.eval (Real.exp (-E x)))^2 ∂μ) :
    ∀ᵐ x ∂μ.restrict {x | E x=0}, p x=0 := by
  let A : Set X := {x | E x=0}
  have hA : MeasurableSet A := measurableSet_eq_fun hEm measurable_const
  have hZ : ∀ᵐ x ∂μ.restrict A, E x=0 := (ae_restrict_iff' hA).2 (Eventually.of_forall fun _ h=>h)
  have hs (s t : ℝ) (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1) :
      0 ≤ ∫ x in A, s*p x*(1+t*p x)^2 ∂μ := by
    have hb := originalU05ConePhysicalHeatBand851 μ E (fun x => (E x+s*p x)*(1+t*p x)^2)
      0 0 hEm hEn (hI s t) (hPoly s t hs ht)
    have hset : {x | E x ∈ Icc (0:ℝ) 0} = A := by ext x; simp [A]
    rw [hset] at hb
    refine le_trans hb ?_
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [hZ] with x hx
    rw [hx,zero_add]
  have hInt (t : ℝ) : Integrable (fun x => p x*(1+t*p x)^2) (μ.restrict A) := by
    have hs := (hI 1 t).integrableOn (s := A)
    apply hs.congr
    filter_upwards [hZ] with x hx
    simp [hx]
  have heq (t : ℝ) (ht : t=1 ∨ t= -1) :
      (∫ x in A, p x*(1+t*p x)^2 ∂μ) = 0 := by
    have h₁ := hs 1 t (Or.inl rfl) ht
    have h₂ := hs (-1) t (Or.inr rfl) ht
    simp only [one_mul] at h₁
    have he : (fun x : X => (-1:ℝ)*p x*(1+t*p x)^2) = fun x => -(p x*(1+t*p x)^2) := by
      funext x;ring
    rw [he,integral_neg] at h₂
    linarith
  exact originalU05ConeZeroEnergy851 (μ.restrict A) p (by simpa using hInt 1)
    (by simpa [sub_eq_add_neg] using hInt (-1)) hMom (by simpa using heq 1 (Or.inl rfl))
    (by simpa [sub_eq_add_neg] using heq (-1) (Or.inr rfl))
#print axioms originalU05ConeZeroPauli851
end XuGap.NativeSchwartz
