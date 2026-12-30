import GaNormClaim
import GaComb

/-!
# Polarize finite superpositions before taking any closures
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorSymmetry
variable {T : Theory}

variable {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem real_pair {x y : ι → H}
    (h : ∀ f, ‖Finsupp.linearCombination ℂ y f‖ = ‖Finsupp.linearCombination ℂ x f‖)
    (f g : ι →₀ ℂ) :
    (⟪Finsupp.linearCombination ℂ y f,Finsupp.linearCombination ℂ y g⟫_ℂ).re =
      (⟪Finsupp.linearCombination ℂ x f,Finsupp.linearCombination ℂ x g⟫_ℂ).re := by
  have e := congrArg (fun u : ℝ => u ^ 2) (h (f + g))
  simp only [map_add,norm_add_sq (𝕜 := ℂ),h] at e
  have j := add_left_cancel (add_right_cancel e)
  exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) j

theorem polarize {x y : ι → H}
    (h : ∀ f, ‖Finsupp.linearCombination ℂ y f‖ = ‖Finsupp.linearCombination ℂ x f‖)
    (i j : ι) : ⟪y i,y j⟫_ℂ = ⟪x i,x j⟫_ℂ := by
  have e := real_pair h (Finsupp.single i 1) (Finsupp.single j 1)
  have f := real_pair h (Finsupp.single i 1) (Finsupp.single j Complex.I)
  exact Complex.ext (by simpa using e) (by simpa [inner_smul_right,Complex.mul_re] using f)

theorem norms : NormClaim := by
  intro T M γ
  let W := {l // Allowed T M l}
  let x : W → T.H := fun l => result T l.1
  let y : W → T.H := fun l => result T (changeLabels T γ l.1)
  constructor
  · intro h l k m t
    exact polarize (x := x) (y := y) h ⟨l,k⟩ ⟨m,t⟩
  · intro r f
    have j (a b : W) : ⟪y a,y b⟫_ℂ = ⟪x a,x b⟫_ℂ := r _ a.2 _ b.2
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_eq_re_inner (𝕜 := ℂ),norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact congrArg Complex.re (combination j f f)

#print axioms SectorSymmetry.real_pair
#print axioms SectorSymmetry.polarize
#print axioms SectorSymmetry.norms
end SectorSymmetry
