import StationarySpinContinuity

/-!
# Common fields and common coefficient rows in the order of the scales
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
variable {α ε M : ℝ} {N l : ℕ} [NeZero m] [NeZero L]
attribute [local instance] cellSide_ne regularHaar_finite regular_compact
variable {k : Fin N → ℕ} {z : Fin N → ℂ} {ap aq : Fin 4 → Bool}

abbrev RowSchedule (m L N : ℕ) [NeZero m] [NeZero L] :=
  (j : Fin N) → RowInput (cellSide m L j.val * L)

def rowEntry (p : RowSchedule m L N) (k : Fin N → ℕ) (z : Fin N → ℂ) (ap : Fin 4 → Bool)
    (U : regularFields m L N ε) (j : Fin N) :=
  let q := fieldPair m L j U.val
  stepRoot (p j) q.2 q.1 (k j) (z j) ap

def rowProduct (p : RowSchedule m L N) (k : Fin N → ℕ) (z : Fin N → ℂ)
    (ap : Fin 4 → Bool) (U : regularFields m L N ε) :=
  ∏ j : Fin N, rowEntry p k z ap U j

def rowDensity (p : RowSchedule m L N) (k : Fin N → ℕ) (z : Fin N → ℂ)
    (ap : Fin 4 → Bool) (g : regularFields m L N ε → ℝ) (U : regularFields m L N ε) :=
  rowProduct p k z ap U * g U

variable {p : RowSchedule m L N}

theorem RowControl.row_continuous (w : RowControl L b α M ε δ)
    (h : ∀ j, (p j).paid α M) (k : Fin N → ℕ) (z : Fin N → ℂ) (ap : Fin 4 → Bool) :
    Continuous (rowProduct (ε:=ε) p k z ap) := by
  refine continuous_finset_prod _ (fun j _ => ?_)
  have e := (fieldPair_continuous m L j).comp
    (continuous_subtype_val (p:=fun U => U ∈ regularFields m L N ε))
  have ht (U : regularFields m L N ε) :
      fieldPair m L j U.val ∈ regularBlock (cellSide m L j.val) L δ :=
    w.regular (regularFields_pair U j)
  exact stepRoot_continuous (m:=cellSide m L j.val) (L:=L) (h j) w.rows.le
    e.snd e.fst continuous_const w.field_nonneg (fun t => (ht t).2.1)
    (fun t => (ht t).1) w.defect ap (k j)

omit [NeZero m] in
theorem period_entry (ha : 0 < α) (hn : Real.exp (-(α/2)*(m:ℝ)) ≤ ε) (j : ℕ) :
    Real.exp (-(α/2)*((cellSide m L j * L:ℕ):ℝ)) ≤ ε := by
  have ht : m ≤ cellSide m L j * L := by
    rw [cellSide_eq,mul_assoc]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (pow_pos (NeZero.pos L) _) (NeZero.pos L))
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr ht)
    (neg_nonpos.mpr (by positivity)))).trans hn

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.RowSchedule
#print axioms XuGap.MagneticGrid.SignedCell.rowEntry
#print axioms XuGap.MagneticGrid.SignedCell.rowProduct
#print axioms XuGap.MagneticGrid.SignedCell.rowDensity
#print axioms XuGap.MagneticGrid.SignedCell.RowControl.row_continuous
#print axioms XuGap.MagneticGrid.SignedCell.period_entry

/-!
# Uniform logarithmic comparison of all the actual graph factors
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
variable {α ε M : ℝ} {N l : ℕ} [NeZero m] [NeZero L]
attribute [local instance] cellSide_ne regularHaar_finite regular_compact
variable {k : Fin N → ℕ} {z : Fin N → ℂ} {ap aq : Fin 4 → Bool}
variable {p : RowSchedule m (oddSide l) N}

theorem RowControl.entry_change (w : RowControl (oddSide l) b α M ε δ)
    (h : ∀ j, (p j).paid α M) (hn : Real.exp (-(α/2)*(m:ℝ)) ≤ ε)
    (hz : ∀ j, ‖z j-1‖ ≤ δ) (k : Fin N → ℕ) (ap aq : Fin 4 → Bool)
    (U : regularFields m (oddSide l) N ε) (j : Fin N) :
    0 < rowEntry p k z ap U j ∧ 0 < rowEntry p k z aq U j ∧
    |Real.log (rowEntry p k z ap U j) - Real.log (rowEntry p k z aq U j)| ≤
      pressureChange (oddSide l) (m*(oddSide l)^j.val) b inverseConstant (projectedChange (M*ε)) := by
  rw [←cellSide_eq]
  exact w.step (h j) (regularFields_pair U j) (period_entry w.rows hn j.val) (hz j) ap aq (k j)

theorem RowControl.product_change (w : RowControl (oddSide l) b α M ε δ)
    (h : ∀ j, (p j).paid α M) (hn : Real.exp (-(α/2)*(m:ℝ)) ≤ ε)
    (hz : ∀ j, ‖z j-1‖ ≤ δ) (hL : 1 < oddSide l)
    (k : Fin N → ℕ) (ap aq : Fin 4 → Bool) (U : regularFields m (oddSide l) N ε) :
    0 < rowProduct p k z ap U ∧ 0 < rowProduct p k z aq U ∧
    |Real.log (rowProduct p k z ap U) - Real.log (rowProduct p k z aq U)| ≤
      ∑' j : ℕ, pressureChange (oddSide l) (m*(oddSide l)^j) b inverseConstant
        (projectedChange (M*ε)) := by
  have he := w.entry_change h hn hz k ap aq U
  have hb := (show Uniform _ _ _ _ _ _ _ _ _ from w.small).positive
  have hp := (pressure_series hb hL w.change_nonneg inverseConstant (NeZero.pos m)).1
  unfold rowProduct
  refine ⟨Finset.prod_pos fun j _ => (he j).1,Finset.prod_pos fun j _ => (he j).2.1,?_⟩
  rw [Real.log_prod _ _ (fun j _ => (he j).1.ne'),Real.log_prod _ _ (fun j _ => (he j).2.1.ne'),
    ←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => (he j).2.2).trans ?_)
  rw [Fin.sum_univ_eq_sum_range
    (fun j => pressureChange (oddSide l) (m*(oddSide l)^j) b inverseConstant (projectedChange (M*ε)))]
  exact hp.sum_le_tsum _ (fun _ _ => pressureChange_nonneg _ _ _ _ w.change_nonneg)

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.RowControl.entry_change
#print axioms XuGap.MagneticGrid.SignedCell.RowControl.product_change

/-!
# The actual normalized occupied factors over every common nonnegative density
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
variable {α ε M : ℝ} {N l : ℕ} [NeZero m] [NeZero L]
attribute [local instance] cellSide_ne regularHaar_finite regular_compact
variable {k : Fin N → ℕ} {z : Fin N → ℂ} {ap aq : Fin 4 → Bool}
variable {p : RowSchedule m (oddSide l) N}

theorem RowControl.densities (w : RowControl (oddSide l) b α M ε δ)
    (h : ∀ j, (p j).paid α M) (hn : Real.exp (-(α/2)*(m:ℝ)) ≤ ε)
    (hz : ∀ j, ‖z j-1‖ ≤ δ) (hL : 1 < oddSide l)
    (k : Fin N → ℕ) (ap aq : Fin 4 → Bool)
    {μ : Measure (regularFields m (oddSide l) N ε)} {g : regularFields m (oddSide l) N ε → ℝ}
    (hw : Integrable g μ) (hg : 0 ≤ g) (hq : 0 < ∫ t, g t ∂μ) :
    let X := rowDensity p k z ap g
    let Y := rowDensity p k z aq g
    let P := ∫ t, X t ∂μ
    let Q := ∫ t, Y t ∂μ
    Integrable X μ ∧ Integrable Y μ ∧ 0 < P ∧ 0 < Q ∧
    (∫ t, |X t/P-Y t/Q| ∂μ) ≤ comparisonCost
      (∑' j : ℕ, pressureChange (oddSide l) (m*(oddSide l)^j) b inverseConstant
        (projectedChange (M*ε))) := by
  have he := w.product_change h hn hz hL k ap aq
  have h1 := weighted_positive (w.row_continuous h k z ap) (fun t => (he t).1) hw hg hq
  have h2 := weighted_positive (w.row_continuous h k z aq) (fun t => (he t).2.1) hw hg hq
  intro X Y P Q
  refine ⟨h1.1,h2.1,h1.2,h2.2,normalized_comparison h1.1 h2.1 rfl rfl h1.2 h2.2
    (Real.one_le_exp (tsum_nonneg fun _ => pressureChange_nonneg _ _ _ _ w.change_nonneg)) ?_⟩
  refine Eventually.of_forall fun t => ?_
  obtain ⟨hp,hr,ht⟩ := he t
  obtain ⟨hl,hu⟩ := positive_ratio hp hr ht
  exact ⟨(mul_le_mul_of_nonneg_right hl (hg t)).trans_eq (mul_assoc _ _ _),
    (mul_le_mul_of_nonneg_right hu (hg t)).trans_eq (mul_assoc _ _ _)⟩

theorem RowControl.Haar_densities (w : RowControl (oddSide l) b α M ε δ)
    (h : ∀ j, (p j).paid α M) (hn : Real.exp (-(α/2)*(m:ℝ)) ≤ ε)
    (hz : ∀ j, ‖z j-1‖ ≤ δ) (hL : 1 < oddSide l)
    (k : Fin N → ℕ) (ap aq : Fin 4 → Bool) :
    let μ := regularHaar m (oddSide l) N ε
    let g : regularFields m (oddSide l) N ε → ℝ := fun _ => 1
    let X := rowDensity p k z ap g
    let Y := rowDensity p k z aq g
    let P := ∫ t, X t ∂μ
    let Q := ∫ t, Y t ∂μ
    Integrable X μ ∧ Integrable Y μ ∧ 0 < P ∧ 0 < Q ∧
    (∫ t, |X t/P-Y t/Q| ∂μ) ≤ comparisonCost
      (∑' j : ℕ, pressureChange (oddSide l) (m*(oddSide l)^j) b inverseConstant
        (projectedChange (M*ε))) := by
  obtain ⟨h1,h2⟩ := regularHaar_constant m (oddSide l) N w.cap
  exact w.densities h hn hz hL k ap aq h1 (fun _ => zero_le_one) h2

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.RowControl.densities
#print axioms XuGap.MagneticGrid.SignedCell.RowControl.Haar_densities
