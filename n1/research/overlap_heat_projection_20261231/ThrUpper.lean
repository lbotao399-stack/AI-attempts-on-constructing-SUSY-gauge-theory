import ThrTime
import HdtEnd

/-!
# A one-sided comparison at fixed times suffices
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

theorem small (b : Fields T) (pos : ∀ q, 0 < r q) (mean : MeanLimit T e h L A)
    (a : Comparison Upper T e h L A r) : SmallVariance T e h L := by
  obtain ⟨H,n,i,c,R,κ,K,f,g,p⟩ := a
  intro i j ε hε
  obtain ⟨y,hy,cmp⟩ := p i j
  have l := long_time R g y
  rw [hy] at l
  obtain ⟨k,hk⟩ := (l.eventually (gt_mem_nhds
    (show ‖A i j‖ ^ 2 < ‖A i j‖ ^ 2 + ε from lt_add_of_pos_right _ hε))).exists
  obtain ⟨c,h₁,h₂⟩ := exists_between hk
  have lo : c - ε < ‖A i j‖ ^ 2 := sub_lt_iff_lt_add.mpr h₂
  filter_upwards [cmp k c h₁,((mean i j).norm.pow 2).eventually (lt_mem_nhds lo)]
    with q upper lower
  have m : UnitMass (atTime κ r k q) := heat_mass f (mul_pos (by positivity) (pos q))
  refine ⟨atTime κ r k q,m,?_⟩
  rw [four_two b _ _ _ _ m]
  exact sub_lt_comm.mp ((sub_lt_sub_right upper ε).trans lower)

#print axioms HeatLimit.small
end HeatLimit
