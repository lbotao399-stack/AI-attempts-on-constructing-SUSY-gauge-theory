import SignedChangeRegular

/-!
# The centered occupied scalar on one common chain of regular fields
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexOrder
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativeTorusWeight (Site)
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualNativeTorusLift (Torus)
open XuGap.ActualNativePhysicalSignDefect
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 170000
variable {m L : ℕ} {I J K : Type} {a b δ : ℝ}

open MeasureTheory Filter Topology
open XuGap.ActualNativeFinitePath
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure gaugeHaar)
open XuGap.ActualU1AdjointAlgebraU01 (adjoint_one)
open XuGap.ActualMagneticSignedPaths (Step stepVector)
open XuGap.ActualNativeTorusWeight (torusShift)
open XuGap.ActualNativeSpinColorLift (colorLift_one)
open XuGap.ActualNativeQColor (COp)
variable {n N : ℕ} [NeZero n] [NeZero m] [NeZero L]
attribute [local instance] cellSide_ne
attribute [local instance] regularHaar_finite regular_compact
variable {k : Fin N → ℕ} {z : Fin N → ℂ} {ap aq : Fin 4 → Bool}

def historyEntry (k : Fin N → ℕ) (z : Fin N → ℂ) (ap : Fin 4 → Bool)
    (U : regularFields m L N δ) (j : Fin N) :=
  let p := fieldPair m L j U.val
  occupiedRoot (signed (L:=L) p.2 ap) p.1 (k j) (((L-1)/2) + L*k j) (z j) 0

def historyProduct (k : Fin N → ℕ) (z : Fin N → ℂ) (ap : Fin 4 → Bool)
    (U : regularFields m L N δ) :=
  ∏ j : Fin N, historyEntry k z ap U j

theorem historyEntry_continuous (hd : 0 ≤ δ) (hs : loss δ ≤ 1/2)
    (k : Fin N → ℕ) (z : Fin N → ℂ) (ap : Fin 4 → Bool) (j : Fin N) :
    Continuous (fun U : regularFields m L N δ => historyEntry k z ap U j) := by
  have h := (fieldPair_continuous m L j).comp
    (continuous_subtype_val (p:=fun U => U ∈ regularFields m L N δ))
  have hχ : ∀ i, ‖signs ap i‖ = 1 := fun i => by unfold signs; split <;> simp
  exact occupiedRoot_continuous (m:=cellSide m L j.val) (L:=L) h.snd h.fst
    continuous_const continuous_const hχ _ _ hd
    (fun U => (regularFields_pair U j).2.1) (fun U => (regularFields_pair U j).1) hs

theorem historyProduct_continuous (hd : 0 ≤ δ) (hs : loss δ ≤ 1/2)
    (k : Fin N → ℕ) (z : Fin N → ℂ) (ap : Fin 4 → Bool) :
    Continuous (historyProduct (m:=m) (L:=L) (δ:=δ) k z ap) :=
  continuous_finset_prod _ (fun j _ => historyEntry_continuous hd hs k z ap j)

theorem weighted_positive {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {μ : Measure Ω} {X g : Ω → ℝ}
    (hx : Continuous X) (hp : ∀ t, 0 < X t)
    (hw : Integrable g μ) (hg : 0 ≤ g) (hq : 0 < ∫ t, g t ∂μ) :
    Integrable (fun t => X t*g t) μ ∧ 0 < ∫ t, X t*g t ∂μ := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hx.continuousOn
  have hi := hw.bdd_mul hx.aestronglyMeasurable ⟨C,fun t => hC t (Set.mem_univ t)⟩
  have hn : 0 ≤ (fun t => X t*g t) := fun t => mul_nonneg (hp t).le (hg t)
  refine ⟨hi,(integral_pos_iff_support_of_nonneg hn hi).mpr ?_⟩
  have h := (integral_pos_iff_support_of_nonneg hg hw).mp hq
  refine h.trans_le (measure_mono ?_)
  intro t ht
  exact mul_ne_zero (hp t).ne' ht

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.historyEntry
#print axioms XuGap.MagneticGrid.SignedCell.historyProduct
#print axioms XuGap.MagneticGrid.SignedCell.historyEntry_continuous
#print axioms XuGap.MagneticGrid.SignedCell.historyProduct_continuous
#print axioms XuGap.MagneticGrid.SignedCell.weighted_positive

/-!
# Exact product bound with the same intermediate field in consecutive steps
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexOrder
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativeTorusWeight (Site)
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualNativeTorusLift (Torus)
open XuGap.ActualNativePhysicalSignDefect
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 170000
variable {m L : ℕ} {I J K : Type} {a b δ : ℝ}

open MeasureTheory Filter Topology
open XuGap.ActualNativeFinitePath
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure gaugeHaar)
open XuGap.ActualU1AdjointAlgebraU01 (adjoint_one)
open XuGap.ActualMagneticSignedPaths (Step stepVector)
open XuGap.ActualNativeTorusWeight (torusShift)
open XuGap.ActualNativeSpinColorLift (colorLift_one)
open XuGap.ActualNativeQColor (COp)
variable {n N : ℕ} [NeZero n] [NeZero m] [NeZero L]
attribute [local instance] cellSide_ne
attribute [local instance] regularHaar_finite regular_compact
variable {k : Fin N → ℕ} {z : Fin N → ℂ} {ap aq : Fin 4 → Bool}

variable {l : ℕ}

theorem historyEntry_change
    (hd : 0 ≤ δ) (hs : loss δ ≤ 1/2)
    (h : control (oddSide l) b nativeRate (Real.exp (8*nativeRate)) endCost (2*endCost)
      inverseConstant δ) (hz : ∀ j, ‖z j-1‖ ≤ δ)
    (k : Fin N → ℕ) (ap aq : Fin 4 → Bool) (U : regularFields m (oddSide l) N δ) (j : Fin N) :
    0 < historyEntry k z ap U j ∧ 0 < historyEntry k z aq U j ∧
    |Real.log (historyEntry k z ap U j) - Real.log (historyEntry k z aq U j)| ≤
      pressureChange (oddSide l) (m*(oddSide l)^j.val) b inverseConstant 0 := by
  let n := cellSide m (oddSide l) j.val
  let p := fieldPair m (oddSide l) j U.val
  have h1 := regularFields_pair U j
  have ht (r : Fin 4 → Bool) :
      PairData (signed (m:=n) (L:=oddSide l) p.2 r) p.1 (k j) (joinHalf l (k j))
        (z j • smoothColumn (signed p.2 r)) 0 (smoothRow (oddSide l)) (smoothExtension (oddSide l))
        b nativeRate (Real.exp (8*nativeRate)) endCost (2*endCost) inverseConstant δ :=
    smooth_data _ _ (hz j) h hs h1.2.1 h1.1 h1.2.2 ((both_zero _ _).mono hd) (smooth_frame _ _)
  have he : (oddSide l-1)/2 = l := by unfold oddSide; omega
  simp only [historyEntry,he,←cellSide_eq]
  exact (ht ap).spin_empty (ht aq) (hz j) rfl

theorem historyProduct_change
    (hd : 0 ≤ δ) (hs : loss δ ≤ 1/2)
    (h : control (oddSide l) b nativeRate (Real.exp (8*nativeRate)) endCost (2*endCost)
      inverseConstant δ) (hz : ∀ j, ‖z j-1‖ ≤ δ)
    (hL : 1 < oddSide l)
    (k : Fin N → ℕ) (ap aq : Fin 4 → Bool) (U : regularFields m (oddSide l) N δ) :
    0 < historyProduct k z ap U ∧ 0 < historyProduct k z aq U ∧
    |Real.log (historyProduct k z ap U) - Real.log (historyProduct k z aq U)| ≤
      ∑' j : ℕ, pressureChange (oddSide l) (m*(oddSide l)^j) b inverseConstant 0 := by
  have he := historyEntry_change hd hs h hz k ap aq U
  have hb := (show Uniform _ _ _ _ _ _ _ _ _ from h).positive
  have hp := (pressure_series hb hL (show (0:ℝ) ≤ 0 from le_rfl) inverseConstant (NeZero.pos m)).1
  unfold historyProduct
  refine ⟨Finset.prod_pos fun j _ => (he j).1,Finset.prod_pos fun j _ => (he j).2.1,?_⟩
  rw [Real.log_prod _ _ (fun j _ => (he j).1.ne'),Real.log_prod _ _ (fun j _ => (he j).2.1.ne'),
    ←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => (he j).2.2).trans ?_)
  rw [Fin.sum_univ_eq_sum_range
    (fun j => pressureChange (oddSide l) (m*(oddSide l)^j) b inverseConstant 0)]
  exact hp.sum_le_tsum _ (fun _ _ => pressureChange_nonneg _ _ _ _ le_rfl)

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.historyEntry_change
#print axioms XuGap.MagneticGrid.SignedCell.historyProduct_change

/-!
# Normalized comparison for a common positive density and the original two integrals
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexOrder
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativeTorusWeight (Site)
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualNativeTorusLift (Torus)
open XuGap.ActualNativePhysicalSignDefect
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 170000
variable {m L : ℕ} {I J K : Type} {a b δ : ℝ}

open MeasureTheory Filter Topology
open XuGap.ActualNativeFinitePath
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure gaugeHaar)
open XuGap.ActualU1AdjointAlgebraU01 (adjoint_one)
open XuGap.ActualMagneticSignedPaths (Step stepVector)
open XuGap.ActualNativeTorusWeight (torusShift)
open XuGap.ActualNativeSpinColorLift (colorLift_one)
open XuGap.ActualNativeQColor (COp)
variable {n N : ℕ} [NeZero n] [NeZero m] [NeZero L]
attribute [local instance] cellSide_ne
attribute [local instance] regularHaar_finite regular_compact
variable {k : Fin N → ℕ} {z : Fin N → ℂ} {ap aq : Fin 4 → Bool}

variable {l : ℕ}

def historyWeight (k : Fin N → ℕ) (z : Fin N → ℂ) (ap : Fin 4 → Bool)
    (g : regularFields m L N δ → ℝ) (U : regularFields m L N δ) :=
  historyProduct k z ap U * g U

theorem historyWeight_comparison
    (hd : 0 ≤ δ) (hs : loss δ ≤ 1/2)
    (h : control (oddSide l) b nativeRate (Real.exp (8*nativeRate)) endCost (2*endCost)
      inverseConstant δ) (hz : ∀ j, ‖z j-1‖ ≤ δ)
    (hL : 1 < oddSide l)
    (k : Fin N → ℕ) (ap aq : Fin 4 → Bool)
    {μ : Measure (regularFields m (oddSide l) N δ)} {g : regularFields m (oddSide l) N δ → ℝ}
    (hw : Integrable g μ) (hg : 0 ≤ g) (hq : 0 < ∫ t, g t ∂μ) :
    let X := historyWeight k z ap g
    let Y := historyWeight k z aq g
    let P := ∫ t, X t ∂μ
    let Q := ∫ t, Y t ∂μ
    Integrable X μ ∧ Integrable Y μ ∧ 0 < P ∧ 0 < Q ∧
    (∫ t, |X t/P-Y t/Q| ∂μ) ≤ comparisonCost
      (∑' j : ℕ, pressureChange (oddSide l) (m*(oddSide l)^j) b inverseConstant 0) := by
  have he := historyProduct_change hd hs h hz hL k ap aq (m:=m)
  have h1 := weighted_positive (historyProduct_continuous hd hs k z ap)
    (fun t => (he t).1) hw hg hq
  have h2 := weighted_positive (historyProduct_continuous hd hs k z aq)
    (fun t => (he t).2.1) hw hg hq
  intro X Y P Q
  refine ⟨h1.1,h2.1,h1.2,h2.2,normalized_comparison h1.1 h2.1 rfl rfl h1.2 h2.2
    (Real.one_le_exp (tsum_nonneg fun _ => pressureChange_nonneg _ _ _ _ le_rfl)) ?_⟩
  refine Eventually.of_forall fun t => ?_
  obtain ⟨hp,hr,ht⟩ := he t
  obtain ⟨hl,hu⟩ := positive_ratio hp hr ht
  exact ⟨(mul_le_mul_of_nonneg_right hl (hg t)).trans_eq (mul_assoc _ _ _),
    (mul_le_mul_of_nonneg_right hu (hg t)).trans_eq (mul_assoc _ _ _)⟩

theorem regularHaar_constant (m L N : ℕ) [NeZero m] [NeZero L] (hd : 0 < δ) :
    Integrable (fun _ => (1:ℝ)) (regularHaar m L N δ) ∧
    0 < ∫ _t, (1:ℝ) ∂regularHaar m L N δ := by
  have hi := regular_integrable (m:=m) (L:=L) (N:=N) (δ:=δ) (continuous_const (y:=(1:ℝ)))
  refine ⟨hi,(integral_pos_iff_support_of_nonneg (fun _ => zero_le_one) hi).mpr ?_⟩
  simpa [Function.support] using regularHaar_positive m L N hd

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.historyWeight
#print axioms XuGap.MagneticGrid.SignedCell.historyWeight_comparison
#print axioms XuGap.MagneticGrid.SignedCell.regularHaar_constant

/-!
# One cutoff-independent estimate, including nonzero regular Haar denominators
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexOrder
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativeTorusWeight (Site)
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualNativeTorusLift (Torus)
open XuGap.ActualNativePhysicalSignDefect
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 170000
variable {m L : ℕ} {I J K : Type} {a b δ : ℝ}

open MeasureTheory Filter Topology
open XuGap.ActualNativeFinitePath
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure gaugeHaar)
open XuGap.ActualU1AdjointAlgebraU01 (adjoint_one)
open XuGap.ActualMagneticSignedPaths (Step stepVector)
open XuGap.ActualNativeTorusWeight (torusShift)
open XuGap.ActualNativeSpinColorLift (colorLift_one)
open XuGap.ActualNativeQColor (COp)
variable {n N : ℕ} [NeZero n] [NeZero m] [NeZero L]
attribute [local instance] cellSide_ne
attribute [local instance] regularHaar_finite regular_compact
variable {k : Fin N → ℕ} {z : Fin N → ℂ} {ap aq : Fin 4 → Bool}

theorem smooth_history :
    ∃ b ε : ℝ, 0 < b ∧ 0 < ε ∧
      ∀ (l : ℕ), 1 < oddSide l →
        Tendsto (fun m : ℕ => comparisonCost
          (∑' j : ℕ, pressureChange (oddSide l) (m*(oddSide l)^j) b inverseConstant 0)) atTop (𝓝 0) ∧
        ∀ (m N : ℕ) [NeZero m] (δ : ℝ), 0 < δ → δ*(oddSide l:ℝ)^56 ≤ ε →
        ∀ (z : Fin N → ℂ), (∀ j, ‖z j-1‖ ≤ δ) →
        ∀ (k : Fin N → ℕ) (ap aq : Fin 4 → Bool)
          (μ : Measure (regularFields m (oddSide l) N δ)) (g : regularFields m (oddSide l) N δ → ℝ),
          Integrable g μ → 0 ≤ g → 0 < (∫ t, g t ∂μ) →
          let X := historyWeight k z ap g
          let Y := historyWeight k z aq g
          let P := ∫ t, X t ∂μ
          let Q := ∫ t, Y t ∂μ
          Integrable X μ ∧ Integrable Y μ ∧ 0 < P ∧ 0 < Q ∧
          (∫ t, |X t/P-Y t/Q| ∂μ) ≤ comparisonCost
            (∑' j : ℕ, pressureChange (oddSide l) (m*(oddSide l)^j) b inverseConstant 0) := by
  obtain ⟨b,ε,hb,hε,h⟩ := cell_threshold native_positive (Real.exp_pos (8*nativeRate)).le
    end_pos.le (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) end_pos.le) inverseConstant
  refine ⟨b,ε,hb,hε,fun l hL => ⟨comparison_limit hb hL le_rfl inverseConstant,?_⟩⟩
  intro m N _ δ hd hs z hz k ap aq μ g hw hg hq
  obtain ⟨h1,h2⟩ := h (oddSide l) δ hd.le hs
  exact historyWeight_comparison hd.le h2 h1 hz hL k ap aq hw hg hq

theorem smooth_Haar_history :
    ∃ b ε : ℝ, 0 < b ∧ 0 < ε ∧
      ∀ (l : ℕ), 1 < oddSide l →
        Tendsto (fun m : ℕ => comparisonCost
          (∑' j : ℕ, pressureChange (oddSide l) (m*(oddSide l)^j) b inverseConstant 0)) atTop (𝓝 0) ∧
        ∀ (m N : ℕ) [NeZero m] (δ : ℝ), 0 < δ → δ*(oddSide l:ℝ)^56 ≤ ε →
        ∀ (z : Fin N → ℂ), (∀ j, ‖z j-1‖ ≤ δ) →
        ∀ (k : Fin N → ℕ) (ap aq : Fin 4 → Bool),
          let μ := regularHaar m (oddSide l) N δ
          let g : regularFields m (oddSide l) N δ → ℝ := fun _ => 1
          let X := historyWeight k z ap g
          let Y := historyWeight k z aq g
          let P := ∫ t, X t ∂μ
          let Q := ∫ t, Y t ∂μ
          Integrable X μ ∧ Integrable Y μ ∧ 0 < P ∧ 0 < Q ∧
          (∫ t, |X t/P-Y t/Q| ∂μ) ≤ comparisonCost
            (∑' j : ℕ, pressureChange (oddSide l) (m*(oddSide l)^j) b inverseConstant 0) := by
  obtain ⟨b,ε,hb,hε,h⟩ := smooth_history
  refine ⟨b,ε,hb,hε,fun l hL => ⟨(h l hL).1,?_⟩⟩
  intro m N _ δ hd hs z hz k ap aq
  obtain ⟨h1,h2⟩ := regularHaar_constant m (oddSide l) N hd
  exact (h l hL).2 m N δ hd hs z hz k ap aq _ _ h1 (fun _ => zero_le_one) h2

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.smooth_history
#print axioms XuGap.MagneticGrid.SignedCell.smooth_Haar_history
