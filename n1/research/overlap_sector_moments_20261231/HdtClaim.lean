import HcnClaim

/-!
# The two successive limits of the heat-damped four-point function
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

def atTime (κ : ℝ → Test) (r : ℕ → ℝ) (k q : ℕ) := κ (((k : ℝ) + 1) * r q)

def four (T : Theory) (h : Fin m → Test) (W V : T.L) (f : Test) : ℝ :=
  ‖Band.smear T.U f (productVector (whole T) h W V)‖ ^ 2

def FourLimit (T : Theory) (e : Basis ι ℂ V) (h : ℕ → Fin m → Test) (L : ℕ → V →ₗ[ℂ] T.L)
    (A : ι → ι → ℂ) (r : ℕ → ℝ) : Prop :=
  ∃ κ : ℝ → Test, Recon.IsHeat κ ∧ ∀ i j, ∃ B : ℕ → ℝ,
    (∀ k, Tendsto (fun q => four T (h q) (L q (e i)) (L q (e j)) (atTime κ r k q))
      atTop (𝓝 (B k))) ∧ Tendsto B atTop (𝓝 (‖A i j‖ ^ 2))

def DecayClaim : Prop :=
  ∀ {T : Theory} {V ι : Type} [AddCommGroup V] [Module ℂ V]
    {m : ℕ} {e : Basis ι ℂ V} {h : ℕ → Fin m → Test} {L : ℕ → V →ₗ[ℂ] T.L}
    {A : ι → ι → ℂ} {r : ℕ → ℝ}, Fields T → (∀ q, 0 < r q) →
      MeanLimit T e h L A → FourLimit T e h L A r → SmallVariance T e h L

#print axioms SectorMoments.atTime
#print axioms SectorMoments.four
#print axioms SectorMoments.FourLimit
#print axioms SectorMoments.DecayClaim
end SectorMoments
