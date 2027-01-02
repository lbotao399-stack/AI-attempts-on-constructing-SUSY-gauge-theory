import StripSupport

/-! # Exact cancellation of additive half readings in the signed residual -/
namespace Paper.Reflection
open MeasureTheory Occupied
noncomputable section
variable {N : ℕ+}

/-- The part of one half retained in the conditional reconstruction. -/
def stripHalfEdges (N : ℕ+) (j : ℕ) :=
  boundaryEdges N ∪ (positiveEdges N ∩ stripEdges N j)

theorem frozenPair_half (U : GaugeField (N*2)) (j : ℕ) :
    ∀ᵐ V ∂spliceMeasure U (frozenHalf U j), ∀ e ∈ stripHalfEdges N j,
      V e = U e ∧ mirrorFineLinks V e = U e := by
  rw [frozenHalf_splice]
  apply ae_all_iff.mpr
  intro e
  apply ae_all_iff.mpr
  intro he
  apply (ae_map_iff (frozenPair_continuous j U).measurable.aemeasurable
    (p := fun V => V e = U e ∧ mirrorFineLinks V e = U e)
    ((measurableSet_eq_fun (measurable_pi_apply e) measurable_const).inter
      (measurableSet_eq_fun ((measurable_pi_apply e).comp (mirrorFineLinks_continuous N).measurable)
        measurable_const))).mpr
  refine ae_of_all _ fun z => ?_
  unfold frozenPair
  rw [splice_mirror]
  rcases Finset.mem_union.mp he with h|h
  · rw [splice_boundary _ _ _ h,splice_boundary _ _ _ h]
    exact ⟨rfl,rfl⟩
  · obtain ⟨hp,hf⟩ := Finset.mem_inter.mp h
    rw [splice_positive _ _ _ hp,splice_positive _ _ _ hp]
    simp [linkPatch,hf]

variable (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w)
    (O : GaugeField (N*2) → Grassmann N) {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)
    (A : GaugeField (N*2) → ℂ)
    (hl : ∀ U V, (∀ e ∈ stripHalfEdges N ⌈3072 * Real.log (N.val:ℝ)^2⌉₊, U e = V e) → A U = A V)
    (ha : ∀ U, wilsonWeight β w U ≠ 0 →
      amplitude (opposite N) (fermionLinks U) (O U) =
        (‖gluinoIntegral (opposite N) (fermionLinks U) m 0‖ : ℂ) *
          ((A U + A (mirrorFineLinks U))/2))

include hw hm hm1 hl ha

theorem stripDiagonal_additive (U : GaugeField (N*2)) (hU : wilsonWeight β w U ≠ 0) :
    stripDiagonal β (opposite N) O w m U = A U := by
  let j := ⌈3072 * Real.log (N.val:ℝ)^2⌉₊
  let μ := spliceLaw β U (frozenHalf U j) w
  have hp := frozenHalf_mass_pos β hw (opposite N) j U hU hm hm1
  have hf : ∀ᵐ V ∂μ, ∀ e ∈ stripHalfEdges N j, V e = U e ∧ mirrorFineLinks V e = U e :=
    (frozenPair_half U j).filter_mono
      (Measure.AbsolutelyContinuous.ae_le (withDensity_absolutelyContinuous _ _))
  have hw' : Continuous (wilsonWeight (N:=N*2) β w) := (wilsonFamily N β hw).continuous
  have hv : ∀ᵐ V ∂μ, wilsonWeight β w V ≠ 0 := by
    rw [show μ = spliceLaw β U (frozenHalf U j) w from rfl,
      spliceLaw,ae_withDensity_iff hw'.measurable.ennreal_ofReal]
    exact ae_of_all _ fun V h he => h (by simp [he])
  change baseMoment (opposite N) μ O / (massPartition (opposite N) μ m : ℂ) = A U
  apply (div_eq_iff (Complex.ofReal_ne_zero.mpr hp.ne')).mpr
  rw [baseMoment,massPartition,← integral_complex_ofReal,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hf,hv] with V hV he
  rw [ha V he,hl V U (fun e h => (hV e h).1),
    hl (mirrorFineLinks V) U (fun e h => (hV e h).2)]
  ring

theorem stripMixed_additive : stripMixed β hw O m = 0 := by
  have hv : ∀ᵐ U ∂weightLaw (wilsonFamily N β hw), wilsonWeight β w U ≠ 0 := by
    let W := wilsonFamily N β hw
    change ∀ᵐ U ∂weightLaw W, W.density U ≠ 0
    rw [weightLaw,ae_withDensity_iff W.continuous.measurable.ennreal_ofReal]
    exact ae_of_all _ fun V h he => h (by simp [he])
  unfold stripMixed
  apply integral_eq_zero_of_ae
  filter_upwards [hv] with U hU
  have hmU : wilsonWeight β w (mirrorFineLinks U) ≠ 0 := by
    rwa [wilsonWeight_mirror β hw]
  rw [stripPrediction,stripDiagonal_additive β hw O hm hm1 A hl ha U hU,
    stripDiagonal_additive β hw O hm hm1 A hl ha _ hmU,ha U hU,sub_self]
  rfl

end
end Paper.Reflection
