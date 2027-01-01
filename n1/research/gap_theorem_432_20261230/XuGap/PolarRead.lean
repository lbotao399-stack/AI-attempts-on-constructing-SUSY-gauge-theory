import XuGap.RootRemoval
import XuGap.TwoCircles

/-!
# Testing the trilinear compressed field on its translated orbit
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {P : ℝ → H →L[ℂ] H} {Ω : H} {S a b : ℝ}
    {X Y : ℝ → ℝ → H →L[ℂ] H}

variable (T : ShellTranslations P Ω)

def ShellTranslations.read (f : 𝓢(Momentum,ℂ)) :
    (ℝ → H →L[ℂ] H) →ₗ[ℂ] ℝ → ℝ → H →L[ℂ] H where
  toFun B E s := shellRead f (s*E) (fun x => T.shift E x (B E))
  map_add' B C := by
    funext E s
    simp only [shellRead,Pi.add_apply,map_add,smul_add]
    exact integral_add ((T.regular E (B E)).integrable _ (s*E))
      ((T.regular E (C E)).integrable _ (s*E))
  map_smul' c B := by
    funext E s
    simp only [shellRead,Pi.smul_apply,RingHom.id_apply,map_smul,smul_comm _ c,integral_smul]

theorem ShellTranslations.read_add (f g : 𝓢(Momentum,ℂ)) :
    T.read (f+g) = T.read f + T.read g := by
  apply LinearMap.ext
  intro B
  funext E s
  change shellRead (f+g) (s*E) (fun x => T.shift E x (B E)) =
    shellRead f (s*E) (fun x => T.shift E x (B E)) +
    shellRead g (s*E) (fun x => T.shift E x (B E))
  simp only [shellRead,inverseKernel,map_add,add_apply,add_smul]
  exact integral_add ((T.regular E (B E)).integrable _ (s*E))
    ((T.regular E (B E)).integrable _ (s*E))

theorem ShellTranslations.read_smul (c : ℂ) (f : 𝓢(Momentum,ℂ)) :
    T.read (c • f) = c • T.read f := by
  apply LinearMap.ext
  intro B
  funext E s
  change shellRead (c • f) (s*E) (fun x => T.shift E x (B E)) =
    c • shellRead f (s*E) (fun x => T.shift E x (B E))
  simp only [shellRead,inverseKernel,map_smul,smul_apply,smul_assoc,integral_smul]

def SpinForm.post {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (A : SpinForm U) (L : U →ₗ[ℂ] V) : SpinForm V :=
  A.compr₂ (LinearMap.llcomp ℂ _ _ _ L)

theorem SpinForm.post_apply {U V : Type*}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (A : SpinForm U) (L : U →ₗ[ℂ] V) (u z x : WeylPair) :
    A.post L u z x = L (A u z x) := rfl

abbrev CompressedSpinor (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  SpinForm (ℝ → H →L[ℂ] H)

def ShellTranslations.polar (S a b : ℝ) (A : CompressedSpinor H) :
    𝓢(Momentum,ℂ) →ₗ[ℂ] SpinForm (ShellQuotient P Ω S a b) where
  toFun f := A.post ((shellClass P Ω S a b).comp (T.read f))
  map_add' f g := by
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro z
    apply LinearMap.ext
    intro x
    simp only [SpinForm.post_apply,LinearMap.comp_apply,T.read_add,
      LinearMap.add_apply,map_add]
  map_smul' c f := by
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro z
    apply LinearMap.ext
    intro x
    simp only [SpinForm.post_apply,LinearMap.comp_apply,T.read_smul,
      LinearMap.smul_apply,map_smul,RingHom.id_apply]

end XuGap
