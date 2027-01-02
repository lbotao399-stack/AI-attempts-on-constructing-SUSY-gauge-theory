import StripPrediction

/-! # Nonvanishing of the conditional massive normalization on Wilson support -/
namespace Paper.Reflection
open MeasureTheory Occupied
open scoped ComplexOrder
noncomputable section
variable {N : ℕ+}

private theorem patched_splice_continuous (s : Finset (FineEdge N)) (U : GaugeField (N*2)) :
    Continuous (fun z : GaugeField (N*2) × GaugeField (N*2) =>
      splice U (linkPatch s U z.1) (linkPatch s U z.2)) := by
  have h : Continuous (linkPatch s U) := by
    refine continuous_pi fun e => ?_
    by_cases he : e ∈ s
    · simp only [linkPatch,if_pos he]
      exact continuous_const
    · simp only [linkPatch,if_neg he]
      exact continuous_apply _
  let g := fun z : GaugeField (N*2) × GaugeField (N*2) =>
    (linkPatch s U z.1, linkPatch s U z.2)
  have hg : Continuous g := (h.comp continuous_fst).prodMk (h.comp continuous_snd)
  exact (splice_continuous U).comp hg

theorem frozenPair_continuous (j : ℕ) (U : GaugeField (N*2)) :
    Continuous (frozenPair j U) :=
  patched_splice_continuous (stripEdges N j) U

variable (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w)
include hw

theorem frozenHalf_mass_pos (cut : Lattice N) (j : ℕ) (U : GaugeField (N*2))
    (hU : wilsonWeight β w U ≠ 0) {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) :
    0 < massPartition cut (spliceLaw β U (frozenHalf U j) w) m := by
  let μ := gaugeMeasure (N*2)
  let ν := frozenHalf U j
  let W := wilsonFamily N β hw
  have hW : Continuous (wilsonWeight (N:=N*2) β w) := W.continuous
  haveI := spliceLaw_finite β hw U ν
  have hr := spliceLaw_regular β hw U ν
  refine lt_of_le_of_ne (integral_nonneg fun _ => norm_nonneg _) (Ne.symm ?_)
  intro hz
  have ht := (integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _)
    (gluino_mass_integrable cut hr m).norm).mp hz
  have hv : ∀ᵐ V ∂spliceLaw β U ν w, False := by
    filter_upwards [hr,ht] with V hV he
    exact (gluino_pos cut _ hV hm hm1).ne' (norm_eq_zero.mp he)
  rw [spliceLaw,ae_withDensity_iff hW.measurable.ennreal_ofReal] at hv
  have hv' : ∀ᵐ V ∂spliceMeasure U ν, wilsonWeight β w V = 0 := by
    filter_upwards [hv] with V hV
    exact le_antisymm (le_of_not_gt (fun h => hV (ENNReal.ofReal_pos.mpr h).ne')) (W.nonneg V)
  change ∀ᵐ V ∂spliceMeasure U (frozenHalf U j), wilsonWeight β w V = 0 at hv'
  rw [frozenHalf_splice] at hv'
  have hp := frozenPair_continuous j U
  have he : wilsonWeight β w ∘ frozenPair j U =ᵐ[μ.prod μ] (fun _ => 0) :=
    ae_of_ae_map hp.measurable.aemeasurable hv'
  have he' : wilsonWeight β w (frozenPair j U (U,U)) = 0 :=
    congrFun (((hW.comp hp).ae_eq_iff_eq (μ.prod μ) continuous_const).mp he) (U,U)
  have ha : linkPatch (stripEdges N j) U U = U := by funext e; simp [linkPatch]
  have hb : splice U U (mirrorFineLinks U) = U := by
    funext e
    simp [splice,linkPatch,mirrorFineLinks_twice]
  have hx := wilsonWeight_splice β hw U U (mirrorFineLinks U)
  rw [hb] at hx
  rw [hx] at hU
  change wilsonWeight β w (splice U (linkPatch (stripEdges N j) U U)
    (linkPatch (stripEdges N j) U U)) = 0 at he'
  rw [ha,wilsonWeight_splice β hw] at he'
  exact mul_ne_zero (left_ne_zero_of_mul hU)
    (right_ne_zero_of_mul (left_ne_zero_of_mul hU)) he'

end
end Paper.Reflection
