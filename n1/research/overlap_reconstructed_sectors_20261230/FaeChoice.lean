import FaeTail

/-!
# One cutoff sequence and almost every coupling with common good periods
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open scoped NNReal ENNReal
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors
open TopologicalSpace
open LatticeDag.Split LatticeDag.Construct LatticeDag.BoundsSplit ReconstructedSectors
namespace SourcedLimits
variable {T : Theory}

open LatticeDag.Energy

variable {fam : CouplingFamily} {B : Boxes fam}

theorem vacuum_on_periods (h : BoxLimits B) :
    ∀ᵐ δ ∂volume.restrict fam.I, ∀ (p : ℕ → ℕ) (hp : StrictMono p) (A : ℝ),
      (∀ i, B.H (p i) δ ≤ A) →
      VacuumLower (tr := (fam.tr δ).sub p B.c hp B.mono) (fun i N => B.w δ (p i) (B.c N)) := by
  filter_upwards [ae_all_iff.mpr h.vacuum] with δ v
  intro p hp A b
  refine ⟨A+1,.of_forall fun i => ?_⟩
  let y := (fam.tr δ).side (p i) ^ 4
  have hy : 0 < y := pow_pos (Energy.side_pos (fam := fam) δ (p i)) 4
  have r : Real.exp (-((A + 1) * y)) < Real.exp (-(y * B.H (p i) δ)) := by
    rw [Real.exp_lt_exp,neg_lt_neg_iff,mul_comm (A + 1)]
    exact mul_lt_mul_of_pos_left ((b i).trans_lt (lt_add_one A)) hy
  filter_upwards [(v (p i)).eventually (lt_mem_nhds r)] with N a
  change Real.exp (B.w δ (p i) (B.c N) - (A + 1) * y) ≤
    ‖vac (massless (fam.tr δ)) (p i) (B.c N)‖
  rw [sub_eq_add_neg,Real.exp_add,mul_comm]
  exact (le_div_iff₀ (Real.exp_pos _)).mp (by
    rw [div_eq_mul_inv,← Real.exp_neg,mul_comm ‖_‖]
    exact a.le)

theorem choice_almost_everywhere (h : FamilyLeaves B) :
    ∀ᵐ δ ∂volume.restrict fam.I, ∃ (p : ℕ → ℕ) (hp : StrictMono p),
      Choice ((fam.tr δ).sub p B.c hp B.mono) ∧
        VacuumLower (tr := (fam.tr δ).sub p B.c hp B.mono) (fun i N => B.w δ (p i) (B.c N)) := by
  have a : TendstoInMeasure (volume.restrict fam.I) B.e atTop (fun _ => (0 : ℝ)) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
      (fun i => (h.limits.integrable i).1.aestronglyMeasurable) aestronglyMeasurable_const ?_
    simpa [eLpNorm_one_eq_lintegral_enorm] using mean_energy h
  obtain ⟨q,hq,e⟩ := a.exists_seq_tendsto_ae
  filter_upwards [e,many_bounded h.deficits q,vacuum_on_periods h.limits,
    ae_all_iff.mpr h.limits.ratio,ae_all_iff.mpr h.limits.energy] with δ g b u r v
  obtain ⟨A,w⟩ := b
  obtain ⟨l,hl,z⟩ := extraction_of_frequently_atTop w
  exact ⟨q ∘ l,hq.comp hl,
    ⟨.of_forall fun i => ⟨_, Real.exp_pos _,r (q (l i))⟩,
      fun i => B.e (q (l i)) δ,.of_forall fun i => v (q (l i)),g.comp hl.tendsto_atTop⟩,
    u (q ∘ l) (hq.comp hl) A z⟩

#print axioms SourcedLimits.vacuum_on_periods
#print axioms SourcedLimits.choice_almost_everywhere
end SourcedLimits
