import TexCompact
import TexFatou
import TexNorm

/-!
# The projection identity for limits of packets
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

theorem amplitude_integrable (h : Fields T) (d : Decomposes D) (u : Approx D v w) :
    Integrable (fun x => ‖amplitude D w x‖ ^ 2) D.μ := by
  have i := (pair_limit h d.average (good_fields d) vacuum_approx u).1
  refine (full_sq h d u).1.mono'
    ((continuous_pow 2).comp_aestronglyMeasurable i.aestronglyMeasurable.norm) ?_
  filter_upwards [amplitude_le d w] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact hx

theorem projected_approx (h : Fields T) (sp : T.U.SpectrumIn forwardCone)
    (d : Decomposes D) (u : Approx D v w) : Square D w (‖(proj T v : T.H)‖ ^ 2) := by
  obtain ⟨i,e⟩ := full_sq h d u
  have j := amplitude_integrable h d u
  obtain ⟨X,p,r,s⟩ := u
  let y := fun n a => pkt (D.F a) (X n)
  have c (n : ℕ) : Approx D (pkt (whole T) (X n)) (y n) :=
    ⟨fun _ => X n,fun _ => p n,tendsto_const_nhds,Eventually.of_forall fun _ =>
      tendsto_const_nhds⟩
  refine split_limit (fun n x => ‖amplitude D (y n) x‖ ^ 2) (fun n x => ‖y n x‖ ^ 2)
    (sq_nonneg _) ?_ i j.aestronglyMeasurable
    (Eventually.of_forall fun _ => sq_nonneg _) (amplitude_le d w)
    (fun n => amplitude_integrable h d (c n)) (fun n => (full_sq h d (c n)).1)
    (fun _ => Eventually.of_forall fun _ => sq_nonneg _) (fun n => amplitude_le d (y n)) ?_ ?_ ?_ ?_
  · rw [e]
    exact pow_le_pow_left₀ (norm_nonneg _) (proj_norm _) 2
  · filter_upwards [s] with x hx
    exact ((tendsto_const_nhds (x := ((D.F x).Ω : (D.F x).H))).inner hx).norm.pow 2
  · filter_upwards [s] with x hx using hx.norm.pow 2
  · exact ((proj_limit r).norm.pow 2).congr fun n => (compact_square h sp d (p n)).symm
  · rw [e]
    exact (r.norm.pow 2).congr fun n => (full_sq h d (c n)).2.symm

theorem projected : ProjectedClaim := by
  intro T D h sp d v w u z hz
  have e := MixedVacuum.fixed_eq hz.1 (fixed_proj v) (fun _ hu =>
    (hz.2 _ hu).trans (test_proj hu v).symm)
  rw [e]
  exact projected_approx h sp d (approximate u)

#print axioms HeatLimit.amplitude_integrable
#print axioms HeatLimit.projected_approx
#print axioms HeatLimit.projected
end HeatLimit
