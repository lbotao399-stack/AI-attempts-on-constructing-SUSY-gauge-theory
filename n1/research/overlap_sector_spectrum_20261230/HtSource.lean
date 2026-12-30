import HtClaims
import HtAtom
import HtSpectral
import HtFree
import HtCentral

/-! Baseline properties of arbitrary GoT Borel calculi and realizations. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
open GoT GoT.Theory ChiralValues MixedVacuum SectorSpectrum CyclicSpectrum SectorRank
namespace SectorHeat

theorem central : CentralClaim := by
  intro T X top m S g μ U r u B t ht
  letI := r.2.1
  refine ⟨fun Y => indicator_tests (T := T) (U := U) Y (Filter.EventuallyEq.refl _ _),
    heat_symmetric B ht,fun v => heat_fixed B ht ?_⟩
  exact (u.1 _).mpr ⟨v,rfl⟩

theorem free : FreeLimit := by
  intro ν fin supp
  exact free_limit ν supp

theorem atom : AtomClaim := by
  intro T B v Y hv unit line
  exact free_atom B v Y hv unit line

theorem scalar_of_free {T N : Theory} {B : T.U.BorelCalculus} {a : ℕ → ℝ} {Y : ℕ → T.H}
    (C : N.U.BorelCalculus) (v W : N.H) (hv : Fixed N v) (unit : ‖v‖ = 1)
    (line : ∀ w : N.H, Fixed N w → ∃ c : ℂ, w = c • v)
    (mean : Tendsto (fun q => ⟪(T.Ω : T.H),Y q⟫_ℂ) atTop (𝓝 ⟪v,W⟫_ℂ))
    (mixed : ∀ t, 0 ≤ t → Tendsto (fun q => ⟪Y q, propagate B a t q (Y q)⟫_ℂ)
      atTop (𝓝 ⟪W,C.read (heat t) W⟫_ℂ)) :
    ScalarUV B a Y ⟪v,W⟫_ℂ := by
  refine ⟨mean,C.μ W,C.finite W,C.support W,free_atom C v W hv unit line,?_⟩
  intro t ht
  rw [← C.measure _ (heat_bdd ht) W]
  exact mixed t ht

#print axioms SectorHeat.central
#print axioms SectorHeat.free
#print axioms SectorHeat.atom
#print axioms SectorHeat.scalar_of_free
end SectorHeat
