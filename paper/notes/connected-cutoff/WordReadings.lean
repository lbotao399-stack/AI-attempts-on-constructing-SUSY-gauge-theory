import WordTarget
import ActionDefect

/-! The finite-radius tests entering both Ward arguments may be evaluated
on the original theory, before passing to the word domain. -/
namespace Paper.QuantumTheory
open scoped Topology InnerProductSpace SchwartzMap
noncomputable section
variable (T : QuantumTheory)

theorem restrict_conserved {z y : ℂ}
    (hd : ∀ α (f : 𝓢(Space,ℂ)) (df : Fin 4 → 𝓢(Space,ℂ)),
      (∀ μ x, df μ x = fderiv ℝ f x (EuclideanSpace.single μ 1)) →
      ∑ μ, T.supercurrent z y μ α (df μ) = 0) :
    ∀ α (f : 𝓢(Space,ℂ)) (df : Fin 4 → 𝓢(Space,ℂ)),
      (∀ μ x, df μ x = fderiv ℝ f x (EuclideanSpace.single μ 1)) →
      ∑ μ, T.restrictToWords.supercurrent z y μ α (df μ) = 0 := by
  intro α f df hf
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  simp only [LinearMap.sum_apply,LinearMap.zero_apply,Submodule.coe_sum,
    Submodule.coe_zero,T.restrict_supercurrent_val]
  have he := congrArg T.domain.subtype (LinearMap.congr_fun (hd α f df hf) (T.wordInclusion x))
  simp only [LinearMap.sum_apply,LinearMap.zero_apply,Submodule.subtype_apply,
    Submodule.coe_sum,Submodule.coe_zero] at he
  exact he

theorem restrict_conjugateCurrent (z y : ℂ) (μ α : Fin 4) (f : 𝓢(Space,ℂ))
    (x : T.restrictToWords.domain) :
    T.wordInclusion (T.restrictToWords.conjugateCurrent z y μ α f x) =
      T.conjugateCurrent z y μ α f (T.wordInclusion x) := by
  let L : T.restrictToWords.domain →ₗ[ℂ] T.domain := T.wordInclusion
  change L (T.restrictToWords.conjugateCurrent z y μ α f x) = _
  simp only [conjugateCurrent,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
  rfl

theorem restrict_mixedRegulated (z y : ℂ) (g h : ℕ → 𝓢(Space,ℂ))
    (α β : Fin 2) (ψ χ : T.restrictToWords.domain) (r : ℕ × ℕ) :
    T.restrictToWords.mixedRegulated z y g h α β ψ χ r =
      T.mixedRegulated z y g h α β (T.wordInclusion ψ) (T.wordInclusion χ) r := by
  have he (x : T.restrictToWords.domain) : (x:T.restrictToWords.H) = (T.wordInclusion x:T.H) := rfl
  simp only [mixedRegulated,currentReg,conjugateReg,he,T.restrict_supercurrent,
    T.restrict_conjugateCurrent]
  rfl

theorem restrict_sameRegulated (z y : ℂ) (g h : ℕ → 𝓢(Space,ℂ))
    (α β : Fin 2) (ψ χ : T.restrictToWords.domain) (r : ℕ × ℕ) :
    T.restrictToWords.sameRegulated z y g h α β ψ χ r =
      T.sameRegulated z y g h α β (T.wordInclusion ψ) (T.wordInclusion χ) r := by
  have he (x : T.restrictToWords.domain) : (x:T.restrictToWords.H) = (T.wordInclusion x:T.H) := rfl
  simp only [sameRegulated,currentReg,he,T.restrict_supercurrent]
  rfl

theorem restrict_bilinearFlux (w : ℂ) (α : Fin 2) (u : Bool) (f : 𝓢(Space,ℂ))
    (x : T.restrictToWords.domain) :
    T.wordInclusion (T.restrictToWords.bilinearFlux w α u f x) =
      T.bilinearFlux w α u f (T.wordInclusion x) := by
  let L : T.restrictToWords.domain →ₗ[ℂ] T.domain := T.wordInclusion
  change L (T.restrictToWords.bilinearFlux w α u f x) = _
  unfold bilinearFlux
  split
  · simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
    rfl
  · simp only [LinearMap.zero_apply,map_zero]

theorem restrict_actionDefect (z y w : ℂ) (α : Fin 2) (u : Bool) (f b : 𝓢(Space,ℂ))
    (x : T.restrictToWords.domain) :
    T.wordInclusion (T.restrictToWords.actionDefect z y w α u f b x) =
      T.actionDefect z y w α u f b (T.wordInclusion x) := by
  let L : T.restrictToWords.domain →ₗ[ℂ] T.domain := T.wordInclusion
  change L (T.restrictToWords.actionDefect z y w α u f b x) = _
  have hJ (v : T.restrictToWords.domain) : L (T.restrictToWords.currentReg z y b α v) =
      T.currentReg z y b α (L v) := T.restrict_supercurrent z y 3 (Fin.castAdd 2 α) b v
  have hF (v : T.restrictToWords.domain) : L (T.restrictToWords.field (.bilinear u) f v) =
      T.field (.bilinear u) f (L v) := rfl
  have hB : L (T.restrictToWords.bilinearFlux w α u f x) = T.bilinearFlux w α u f (L x) :=
    T.restrict_bilinearFlux w α u f x
  change L (T.restrictToWords.actionDefect z y w α u f b x) = T.actionDefect z y w α u f b (L x)
  simp only [actionDefect,LinearMap.sub_apply,LinearMap.comp_apply,map_sub,hJ,hF,hB]

end
end Paper.QuantumTheory
