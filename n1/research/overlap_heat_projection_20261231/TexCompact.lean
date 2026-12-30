import TexClaim
import ThtEnd
import Recon.Proof.TubeContinuation

/-!
# Compact packets by dominated convergence on the sectors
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
variable {T : Theory} {D : Decomposition T}
variable {v : T.H} {w : ∀ x, (D.F x).H}

theorem compact_square (h : Fields T) (sp : T.U.SpectrumIn forwardCone)
    (d : Decomposes D) {X : Combo T} (p : X ∈ cpt T) :
    (∫ x, ‖amplitude D (fun a => pkt (D.F a) X) x‖ ^ 2 ∂D.μ) =
      ‖(proj T (pkt (whole T) X) : T.H)‖ ^ 2 := by
  obtain ⟨κ,hκ⟩ := Recon.heatExists
  let t := fun n : ℕ => (n : ℝ) + 1
  have ht : Tendsto t atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  let g := fun n a => ‖Band.smear (D.F a).U (κ (t n)) (pkt (D.F a) X)‖ ^ 2
  have s := fun n => smear_sq h d p (κ (t n))
  have l : Tendsto (fun n => ∫ x, g n x ∂D.μ) atTop
      (𝓝 (‖(proj T (pkt (whole T) X) : T.H)‖ ^ 2)) :=
    (((mixed sp hκ (pkt (whole T) X)).comp ht).norm.pow 2).congr fun n => (s n).2.symm
  refine tendsto_nhds_unique ?_ l
  refine tendsto_integral_of_dominated_convergence
    (fun a => ‖pkt (D.F a) X‖ ^ 2) (fun n => (s n).1.aestronglyMeasurable)
      (average_sq h d.average (good_fields d) p).1 ?_ ?_
  · intro n
    filter_upwards [d.operators] with a ha
    obtain ⟨β,b,hb⟩ := hκ
    dsimp [g]
    rw [abs_of_nonneg (sq_nonneg _)]
    have c := (Recon.damping (D.F a).H (D.F a).U ha.relativity.spectrum β κ b hb).1
      (t n) (by unfold t; positivity) (pkt (D.F a) X)
    gcongr
  filter_upwards [d.operators,d.unique] with a ha hu
  have e := ((single ha.fields ha.relativity.spectrum hu hκ (pkt (D.F a) X)).comp ht).norm.pow 2
  rw [norm_smul,ha.fields.vacuum_norm,mul_one] at e
  exact e

#print axioms HeatLimit.compact_square
end HeatLimit
