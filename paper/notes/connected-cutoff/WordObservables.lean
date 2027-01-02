import WordRestriction

/-! The interaction tests are unchanged. Any supersymmetry already
constructed restricts to the same word vectors with unchanged coefficients.
The charges may still take values in the whole Hilbert space. -/
namespace Paper
open Filter
open scoped Topology InnerProductSpace SchwartzMap
noncomputable section
variable {T : QuantumTheory}

namespace Interacting

theorem word_restriction (hi : Interacting T) : Interacting T.restrictToWords := by
  intro Ω hΩ
  obtain ⟨h₁,h₂,l,f,hl,h₄⟩ := hi (T.wordInclusion Ω) hΩ
  refine ⟨h₁,h₂,l,f,hl,?_⟩
  dsimp only
  simp_rw [T.restrict_word_val]
  exact h₄

end Interacting

namespace QuantumTheory

private def liftWordVector (T : QuantumTheory) :
    T.restrictToWords.domain →ₗ[ℂ] T.domain := T.wordInclusion

theorem restrict_supercurrent (z y : ℂ) (μ α : Fin 4) (f : 𝓢(Space,ℂ))
    (x : T.restrictToWords.domain) :
    T.wordInclusion (T.restrictToWords.supercurrent z y μ α f x) =
      T.supercurrent z y μ α f (T.wordInclusion x) := by
  change T.liftWordVector (T.restrictToWords.supercurrent z y μ α f x) = _
  simp only [supercurrent,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
  rfl

theorem restrict_supercurrent_val (z y : ℂ) (μ α : Fin 4) (f : 𝓢(Space,ℂ))
    (x : T.restrictToWords.domain) :
    (T.restrictToWords.supercurrent z y μ α f x : T.restrictToWords.H) =
      (T.supercurrent z y μ α f (T.wordInclusion x) : T.H) :=
  congrArg T.domain.subtype (T.restrict_supercurrent z y μ α f x)

end QuantumTheory

namespace Supersymmetry

def wordRestriction (S : Supersymmetry T) : Supersymmetry T.restrictToWords where
  Q α := (S.Q α).comp T.wordInclusion
  Qstar α := (S.Qstar α).comp T.wordInclusion
  adjoint α x y := S.adjoint α (T.wordInclusion x) (T.wordInclusion y)
  algebra α β x y := S.algebra α β (T.wordInclusion x) (T.wordInclusion y)
  algebra_zero α β x y := S.algebra_zero α β (T.wordInclusion x) (T.wordInclusion y)
  vacuum α Ω hΩ := S.vacuum α (T.wordInclusion Ω) hΩ
  covariant a A α x y hxy := S.covariant a A α (T.wordInclusion x) (T.wordInclusion y) hxy
  z := S.z
  y := S.y
  conserved α f df hd := by
    apply LinearMap.ext
    intro x
    have hi : Function.Injective T.liftWordVector :=
      Submodule.inclusion_injective T.wordDomain_le
    apply hi
    have hl (μ : Fin 4) :
        T.liftWordVector (T.restrictToWords.supercurrent S.z S.y μ α (df μ) x) =
          T.supercurrent S.z S.y μ α (df μ) (T.wordInclusion x) :=
      T.restrict_supercurrent S.z S.y μ α (df μ) x
    simp only [LinearMap.sum_apply,LinearMap.zero_apply,map_sum,map_zero,hl]
    have he := LinearMap.congr_fun (S.conserved α f df hd) (T.wordInclusion x)
    simpa only [LinearMap.sum_apply,LinearMap.zero_apply] using he
  charge α h hh x y := by
    simp_rw [T.restrict_supercurrent_val]
    exact S.charge α h hh (T.wordInclusion x) (T.wordInclusion y)
  w := S.w
  w_ne := S.w_ne
  transformation α u f g x y hg :=
    S.transformation α u f g (T.wordInclusion x) (T.wordInclusion y) hg

end Supersymmetry
end
end Paper
