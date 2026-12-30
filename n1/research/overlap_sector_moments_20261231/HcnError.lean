import HcnClaim
import HgmEnd
import HsqFinite

/-!
# Second moments of the finite Gram errors tend to zero
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace SectorMoments

variable {T : Theory} {D : Decomposition T} {m : ℕ}
variable {V ι : Type} [AddCommGroup V] [Module ℂ V]

theorem vanishing (e : Basis ι ℂ V) (h : ℕ → Fin m → Test) (L : ℕ → V →ₗ[ℂ] T.L)
    (b : Fields T) (d : Decomposes D) (s : SmallVariance T e h L) (i j : ι) :
    (∀ q, Integrable (fun a => ‖entry (D.F a) (h q) (L q) e i j -
      entry (whole T) (h q) (L q) e i j‖ ^ 2) D.μ) ∧
    Tendsto (fun q => ∫ a, ‖entry (D.F a) (h q) (L q) e i j -
      entry (whole T) (h q) (L q) e i j‖ ^ 2 ∂D.μ) atTop (𝓝 0) := by
  constructor
  · obtain ⟨_,f,p,_⟩ := (s i j 1 one_pos).exists
    exact fun q => (variance b d (h q) (L q (e i)) (L q (e j)) f p).2.2.1
  · refine small (fun _ _ => sq_nonneg _) ?_
    intro ε hε
    filter_upwards [s i j ε hε] with q u
    obtain ⟨f,p,r⟩ := u
    exact (variance b d (h q) (L q (e i)) (L q (e j)) f p).2.2.2.trans_lt r

#print axioms SectorMoments.vanishing
end SectorMoments
