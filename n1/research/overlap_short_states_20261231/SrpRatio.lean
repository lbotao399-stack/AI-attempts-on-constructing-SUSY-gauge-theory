import SrpScale

/-!
# The ratio identity supplies the logarithmic schedule on arbitrary interior subsequences
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace ShortSchedule

open MeanScaling
variable {x r : ℕ → ℝ} {δ : ℝ}

theorem of_ratio (h : Tendsto x atTop atTop) (p : ∀ q, 0 < r q)
    (u : ℝ) {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (t : ∀ᶠ q in atTop, x q = u + c * Real.log (a / r q)) : Schedule x r := by
  refine ⟨h,p,Real.log a + u/c,1/c,by positivity,?_⟩
  filter_upwards [t] with q e
  rw [e,Real.log_div ha.ne' (p q).ne']
  field_simp
  ring

theorem subsequence (s : Schedule x r) {σ : ℕ → ℕ} (h : Tendsto σ atTop atTop) :
    Schedule (x ∘ σ) (r ∘ σ) := by
  obtain ⟨A,B,b,hb⟩ := s.ratio
  exact ⟨s.grows.comp h,fun _ => s.pos _,A,B,b,h.eventually hb⟩

#print axioms ShortSchedule.of_ratio
#print axioms ShortSchedule.subsequence
end ShortSchedule
