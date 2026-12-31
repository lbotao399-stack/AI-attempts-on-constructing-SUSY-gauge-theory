import SrgGram

/-!
# Take the determinant limit by finite sums and products
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace ShortSchedule

variable {m n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem det_limit {A : ℕ → Matrix (Fin m) (Fin m) ℂ} {B : Matrix (Fin m) (Fin m) ℂ}
    (h : ∀ i j, Tendsto (fun q => A q i j) atTop (𝓝 (B i j))) :
    Tendsto (fun q => (A q).det) atTop (𝓝 B.det) := by
  simp only [Matrix.det_apply']
  exact tendsto_finset_sum _ fun σ _ =>
    tendsto_const_nhds.mul (tendsto_finset_prod _ fun i _ => h (σ i) i)

theorem independent : IndependentClaim := by
  intro m H E nh ih ne ie u v h c
  have z := det_limit (A := fun q => gram (v q)) (B := gram u) c
  filter_upwards [z.eventually_ne ((independent_iff _).mp h)] with q l
  exact (independent_iff _).mpr l

#print axioms ShortSchedule.det_limit
#print axioms ShortSchedule.independent
end ShortSchedule
