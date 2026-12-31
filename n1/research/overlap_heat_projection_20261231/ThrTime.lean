import ThrClaim
import ThtEnd

/-!
# The outer time limit and the matching case of the comparison
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace HeatLimit

open SectorMoments

variable {T : Theory} {m : ℕ} {V ι : Type} [AddCommGroup V] [Module ℂ V]
variable {e : Basis ι ℂ V} {h : ℕ → Fin m → Test} {L : ℕ → V →ₗ[ℂ] T.L}
variable {A : ι → ι → ℂ} {r : ℕ → ℝ}

theorem long_time {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : Reference H) {K : ℝ → Test} (hk : Recon.IsHeat K) (y : H) :
    Tendsto (level R K y) atTop (𝓝 (‖⟪R.Ω,y⟫_ℂ‖ ^ 2)) := by
  have ht : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have z := ((line R.spectrum hk R.unit R.invariant R.unique y).comp ht).norm.pow 2
  rw [norm_smul,R.unit,mul_one] at z
  exact z

theorem matched (a : Comparison Matches T e h L A r) : FourLimit T e h L A r := by
  obtain ⟨H,n,i,c,R,κ,K,f,g,p⟩ := a
  refine ⟨κ,f,fun i j => ?_⟩
  obtain ⟨y,b,m⟩ := p i j
  exact ⟨level R K y,m,b ▸ long_time R g y⟩

theorem upper_of_matches (a : Comparison Matches T e h L A r) :
    Comparison Upper T e h L A r := by
  obtain ⟨H,n,i,c,R,κ,K,f,g,p⟩ := a
  refine ⟨H,n,i,c,R,κ,K,f,g,fun i j => ?_⟩
  obtain ⟨y,b,m⟩ := p i j
  refine ⟨y,b,fun k c hc => ?_⟩
  exact Filter.Tendsto.eventually (m k) (gt_mem_nhds hc)

#print axioms HeatLimit.long_time
#print axioms HeatLimit.matched
#print axioms HeatLimit.upper_of_matches
end HeatLimit
