import GaussianProjection.Projection

/-! The selected coordinates are projections of the actual full active law. The same original Gaussian argument can now test every selected product. -/
namespace XuGap.GaussianProjection
noncomputable section
open scoped BigOperators

open MeasureTheory Matrix MagneticGrid
open scoped ENNReal
variable {G I J : Type} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] {C Q : Matrix G G ℝ} {β : ℂ}
open Step17Source.Occupied.Marked ActualPhysicalWindowResidual851 ActiveLaw
open ActualPrincipalGramSpectral851 (actualWindow)
variable {A : Matrix G G ℝ} {O : NativeWindowRoster G} {j : G → ℝ}
  {g K : ℝ} {s : Finset G} (loc : I ↪ G) (live : ∀ i, loc i ∈ s)

omit [Fintype G] [Fintype I] [DecidableEq I] in
def lift (loc : I ↪ G) (live : ∀ i, loc i ∈ s) : I ↪ s :=
  ⟨fun i => ⟨loc i,live i⟩, fun _ _ e => loc.injective (congrArg Subtype.val e)⟩

omit [Fintype G] in
theorem active_project (p : C.PosDef) :
    Measure.map (fun z : s → ℝ => z ∘ lift loc live) (originalGaussianMeasure944 (active s C)⁻¹) =
      originalGaussianMeasure944 (actualWindow C loc)⁻¹ :=
  project (active_pos p s) (lift loc live)

variable {Γ : Type} [Fintype Γ] (lab : Γ ↪ RatioLabel G I)

theorem joint (p : (actualSymCovariance A O).PosDef)
    (b : RatioWords.Joint A O j β g loc lab K) :
    let ν := originalGaussianMeasure944 (active s (actualSymCovariance A O))⁻¹
    let f := fun z : s → ℝ => ∏ γ, selectedRatioMayer A O j β g loc lab γ (z ∘ lift loc live)
    MemLp f 4 ν ∧ eLpNorm f 4 ν ≤
      ENNReal.ofReal (∏ γ, Real.exp (2+8*K) * ratioPrice A O j β g loc (lab γ)) := by
  let F := fun z => ∏ γ, selectedRatioMayer A O j β g loc lab γ z
  have hf : Continuous F := continuous_finsetProd _ (fun γ _ => RatioWords.continuous lab γ)
  have hm : Measurable (fun z : s → ℝ => z ∘ lift loc live) := by fun_prop
  have v := b.2
  rw [← active_project loc live p,memLp_map_measure_iff hf.aestronglyMeasurable hm.aemeasurable,
    eLpNorm_map_measure hf.aestronglyMeasurable hm.aemeasurable] at v
  exact v

end
end XuGap.GaussianProjection
#print axioms XuGap.GaussianProjection.lift
#print axioms XuGap.GaussianProjection.active_project
#print axioms XuGap.GaussianProjection.joint
