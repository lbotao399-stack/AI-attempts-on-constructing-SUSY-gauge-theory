import TargetThinRank.Compare
import TargetThinNull.Lift

/-! The menu is fixed even as the requested precision goes to zero. The cutoff plane may depend on the whole menu. -/

namespace TargetThinRank
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
open TargetThinNull
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : I → E →L[ℂ] ℂ} {H K : Submodule ℂ E}
variable {Ω : Type} {l : Filter Ω} {A : Ω → I → E →L[ℂ] ℂ}

def passes (B : I → E →L[ℂ] ℂ) (s : Finset I) (δ : ℝ)
    (Y : Submodule ℂ E) : Prop :=
  ∀ x ∈ Y, ∀ i ∈ s, ‖B i x‖ ≤ δ * ‖x‖

theorem width [FiniteDimensional ℂ E] (h : IsCompl (common F) K)
    (f : ∀ i, Tendsto (fun a => A a i) l (𝓝 (F i))) :
    ∃ (s : Finset I) (B : ℝ), 0 < B ∧ screen F s = common F ∧
    ∀ δ : ℝ, 0 < δ → ∀ᶠ a in l,
      ∀ Y, passes (A a) s δ Y → ∀ x ∈ Y, ‖x - (common F).projection K h x‖ ≤ B * δ * ‖x‖ := by
  obtain ⟨s,C,p,e,b⟩ := bound F h
  refine ⟨s,2*C,by positivity,e,fun δ u => ?_⟩
  filter_upwards [compare f s u] with a k Y t x hx
  exact (b x _ (by positivity : 0 ≤ 2 * δ * ‖x‖) (k x (t x hx))).trans_eq (by ring)

end
end TargetThinRank

#print axioms TargetThinRank.passes
#print axioms TargetThinRank.width
