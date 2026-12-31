import TexClaim
import HspFatou

/-!
# Pass to limits by applying Fatou both to the component and to its complement
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace HeatLimit

theorem split_limit {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (a b : ℕ → X → ℝ) {s : ℝ}
    (hs : 0 ≤ s) (hs' : s ≤ ∫ x, g x ∂μ)
    (i : Integrable g μ) (j : AEStronglyMeasurable f μ)
    (hf : 0 ≤ᵐ[μ] f) (hfg : f ≤ᵐ[μ] g)
    (ia : ∀ n, Integrable (a n) μ) (ib : ∀ n, Integrable (b n) μ)
    (ha : ∀ n, 0 ≤ᵐ[μ] a n) (hab : ∀ n, a n ≤ᵐ[μ] b n)
    (la : ∀ᵐ x ∂μ, Tendsto (fun n => a n x) atTop (𝓝 (f x)))
    (lb : ∀ᵐ x ∂μ, Tendsto (fun n => b n x) atTop (𝓝 (g x)))
    (sa : Tendsto (fun n => ∫ x, a n x ∂μ) atTop (𝓝 s))
    (sb : Tendsto (fun n => ∫ x, b n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ))) :
    Integrable f μ ∧ (∫ x, f x ∂μ) = s := by
  obtain ⟨hf',le⟩ := SectorMoments.second_bound (g := f) a hs j hf
    (Eventually.of_forall fun _ => le_rfl) ia ha la sa
  refine ⟨hf',le.antisymm ?_⟩
  have t : Tendsto (fun n => ∫ x, b n x - a n x ∂μ) atTop (𝓝 ((∫ x, g x ∂μ) - s)) :=
    (sb.sub sa).congr fun n => (integral_sub (ib n) (ia n)).symm
  have l := SectorMoments.second_bound (g := fun x => g x - f x)
    (fun n x => b n x - a n x) (sub_nonneg.mpr hs')
    (i.aestronglyMeasurable.sub j) (hfg.mono fun _ x => sub_nonneg.mpr x)
    (Eventually.of_forall fun _ => le_rfl) (fun n => (ib n).sub (ia n))
    (fun n => (hab n).mono fun _ x => sub_nonneg.mpr x)
    (by filter_upwards [lb,la] with x hx hy using hx.sub hy) t
  have z := l.2
  simp only [Pi.sub_apply,integral_sub i hf'] at z
  exact (sub_le_sub_iff_left _).mp z

#print axioms HeatLimit.split_limit
end HeatLimit
