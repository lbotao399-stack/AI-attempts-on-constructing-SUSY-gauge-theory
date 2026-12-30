import StationarySpinProjection

/-!
# One strip, one graph bound and one threshold for every odd block width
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

open Filter Topology
variable {α ε M : ℝ}

theorem Uniform.widen {t c c' T D E B : ℝ} (h : Uniform L b c t T D E B δ) (hc : c ≤ c') :
    Uniform L b c' t T D E B δ := by
  have hb := h.positive
  have hp : 0 < c := by linarith [h.strip]
  refine ⟨hb,by linarith [h.strip],h.slots,h.volume,h.cap,h.error,h.inverse,
    h.curvature,h.small,?_,h.correction⟩
  have hB := h.inverse
  have hD := h.cap
  apply le_trans _ h.near
  gcongr

structure RowControl (L : ℕ) (b α M ε δ : ℝ) : Prop where
  rows : 0 < α
  nonneg : 0 ≤ M
  cap : 0 < ε
  field : ε ≤ δ
  graph : projectionSize^2*(M*ε) ≤ δ
  rate_le : rate L b ≤ α/8
  small : control L b nativeRate (Real.exp (8*nativeRate)) endCost (2*endCost) inverseConstant δ
  defect : loss δ ≤ 1/2

def rowCap (M ε : ℝ) := (1+projectionSize^2*M)*ε

theorem row_threshold (hα : 0 < α) (hM : 0 ≤ M) :
    ∃ b τ : ℝ, 0 < b ∧ 0 < τ ∧ ∀ (L : ℕ) [NeZero L] (ε : ℝ),
      0 < ε → ε*(L:ℝ)^56 ≤ τ → RowControl L b α M ε (rowCap M ε) := by
  have hc : 0 < min nativeRate α := lt_min native_positive hα
  obtain ⟨b,τ,hb,ht,h⟩ := cell_threshold hc (Real.exp_pos (8*nativeRate)).le
    end_pos.le (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) end_pos.le) inverseConstant
  refine ⟨b,τ/(1+projectionSize^2*M),hb,by positivity,?_⟩
  intro L _ ε he hw
  have hd : ε ≤ rowCap M ε := le_mul_of_one_le_left he.le (le_add_of_nonneg_right (by positivity))
  have hg : projectionSize^2*(M*ε) ≤ rowCap M ε := by
    unfold rowCap
    rw [add_mul,one_mul,mul_assoc]
    exact le_add_of_nonneg_left he.le
  have ht' : rowCap M ε*(L:ℝ)^56 ≤ τ := by
    rw [rowCap,mul_assoc,mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hw
  obtain ⟨hu,hl⟩ := h L _ (he.le.trans hd) ht'
  unfold control at hu
  have h1 : b ≤ α/8 := by linarith [hu.strip,min_le_right nativeRate α]
  exact ⟨hα,hM,he,hd,hg,(div_le_self hb.le (one_le_pow₀ (width (L:=L)))).trans h1,
    hu.widen (min_le_left _ _),hl⟩

theorem period_threshold (hα : 0 < α) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, Real.exp (-(α/2)*(n:ℝ)) ≤ ε := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-(α/2))).le
    (Real.exp_lt_one_iff.mpr (by linarith : -(α/2) < 0))
  obtain ⟨N,t⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds he))
  refine ⟨N,fun n hn => ?_⟩
  rw [mul_comm,Real.exp_nat_mul]
  exact (t n hn).le

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.Uniform.widen
#print axioms XuGap.MagneticGrid.SignedCell.RowControl
#print axioms XuGap.MagneticGrid.SignedCell.rowCap
#print axioms XuGap.MagneticGrid.SignedCell.row_threshold
#print axioms XuGap.MagneticGrid.SignedCell.period_threshold

/-!
# The graph in exactly the occupied transfer coordinates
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

open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualMagneticGraphProjector (graphC graphC_left graphC_right)
variable {α ε M : ℝ} {l k N : ℕ} [NeZero m] [NeZero L] {z : ℂ}
variable {A : Config m} {U : Config (m*L)} {p : RowInput (m*L)}

def inputGraph (p : RowInput (m*L)) (U : Config (m*L))
    (ap : Fin 4 → Bool) (k : ℕ) : Matrix (Node m (Digit L)) (Node m (Digit L)) ℂ :=
  (p.graph U ap k).submatrix (regrid m L) (regrid m L)

theorem inputGraph_projection (p : RowInput (m*L)) (ap : Fin 4 → Bool) (k : ℕ)
    (hd : 0 ≤ δ) (hU : loops U δ) (hs : loss δ ≤ 1/2) :
    fineOccupied (signed (m:=m) (L:=L) U ap) k * inputGraph p U ap k = 0 ∧
      inputGraph p U ap k * fineOccupied (signed (m:=m) (L:=L) U ap) k = inputGraph p U ap k := by
  have h := occupied_idem (signs ap) (signs_unit ap) k U hd hU (hs.trans_lt (by norm_num))
  unfold fineOccupied inputGraph RowInput.graph
  change (occupied (signs ap) (signs_unit ap) k U).submatrix _ _ * _ = _ ∧
    _ * (occupied (signs ap) (signs_unit ap) k U).submatrix _ _ = _
  rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,
    graphC_left _ _ h,graphC_right _ _ h]
  exact ⟨rfl,rfl⟩

theorem RowControl.rate_limits (w : RowControl L b α M ε δ) :
    0 < rate L b ∧ rate L b ≤ nativeRate := by
  have e := w.small.rate le_rfl
  exact ⟨e.1,(le_mul_of_one_le_right e.1.le width).trans e.2⟩

omit [NeZero L] in
theorem RowControl.field_nonneg (w : RowControl L b α M ε δ) : 0 ≤ δ :=
  w.cap.le.trans w.field

omit [NeZero L] in
theorem RowControl.change_nonneg (w : RowControl L b α M ε δ) :
    0 ≤ projectedChange (M*ε) := projectedChange_nonneg (mul_nonneg w.nonneg w.cap.le)

theorem RowControl.regular (w : RowControl L b α M ε δ)
    (h : (A,U) ∈ regularBlock m L ε) : (A,U) ∈ regularBlock m L δ :=
  ⟨fun x s t => (h.1 x s t).trans w.field,
    fun x s t => (h.2.1 x s t).trans w.field,fun x s => (h.2.2 x s).trans w.field⟩

theorem RowControl.size (w : RowControl L b α M ε δ)
    (h : p.paid α M) (hU : loops U ε) (hn : Real.exp (-(α/2)*((m*L:ℕ):ℝ)) ≤ ε)
    (ap : Fin 4 → Bool) (k : ℕ) :
    Both (weight m (rate L b) (digits L) (digits L)) (inputGraph p U ap k) δ := by
  have t := h.graph_bound ap k hU w.rows.le w.nonneg hn w.rate_limits.1.le w.rate_le
    w.rate_limits.2 w.field_nonneg (fun x s r => (hU x s r).trans w.field) w.defect
  exact (t.relabel (regrid m L)).mono w.graph

theorem RowControl.change (w : RowControl L b α M ε δ)
    (h : p.paid α M) (hU : loops U ε) (hn : Real.exp (-(α/2)*((m*L:ℕ):ℝ)) ≤ ε)
    (ap aq : Fin 4 → Bool) (k : ℕ) (c : Site (m*L)) :
    let f := ballHeight (rate L b) (((m*L:ℕ):ℝ)/2) c
    let v := turnNode (digits L) (rootFrame (signs ap) (signs aq) c)
    Both (legWeight (legNode (digits L) f) (legNode (digits L) f))
      (turn v v (inputGraph p U ap k)-inputGraph p U aq k) (projectedChange (M*ε)) := by
  have t := h.graph_change ap aq k hU w.rows.le w.nonneg hn w.rate_limits.1.le w.rate_le
    w.rate_limits.2 w.field_nonneg (fun x s r => (hU x s r).trans w.field) w.defect c
  exact t.relabel (regrid m L)

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.inputGraph
#print axioms XuGap.MagneticGrid.SignedCell.inputGraph_projection
#print axioms XuGap.MagneticGrid.SignedCell.RowControl.rate_limits
#print axioms XuGap.MagneticGrid.SignedCell.RowControl.field_nonneg
#print axioms XuGap.MagneticGrid.SignedCell.RowControl.change_nonneg
#print axioms XuGap.MagneticGrid.SignedCell.RowControl.regular
#print axioms XuGap.MagneticGrid.SignedCell.RowControl.size
#print axioms XuGap.MagneticGrid.SignedCell.RowControl.change

/-!
# The smooth occupied Gram root with the stationary input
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

open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualMagneticGraphProjector (graphC graphC_left graphC_right)
variable {α ε M : ℝ} {l k N : ℕ} [NeZero m] [NeZero L] {z : ℂ}
variable {A : Config m} {U : Config (m*L)} {p : RowInput (m*L)}

def stepRoot (p : RowInput (m*L)) (U : Config (m*L)) (A : Config m)
    (k : ℕ) (z : ℂ) (ap : Fin 4 → Bool) :=
  occupiedRoot (signed (L:=L) U ap) A k ((L-1)/2+L*k) z (inputGraph p U ap k)

variable {V : Config (m*oddSide l)} {q : RowInput (m*oddSide l)}

theorem RowControl.data (w : RowControl (oddSide l) b α M ε δ)
    (h : q.paid α M) (hv : (A,V) ∈ regularBlock m (oddSide l) ε)
    (hn : Real.exp (-(α/2)*((m*oddSide l:ℕ):ℝ)) ≤ ε)
    (hz : ‖z-1‖ ≤ δ) (ap : Fin 4 → Bool) (k : ℕ) :
    PairData (signed (L:=oddSide l) V ap) A k (joinHalf l k)
      (z • smoothColumn (signed V ap)) (inputGraph q V ap k)
      (smoothRow (oddSide l)) (smoothExtension (oddSide l))
      b nativeRate (Real.exp (8*nativeRate)) endCost (2*endCost) inverseConstant δ := by
  have he := w.regular hv
  exact smooth_data _ _ hz w.small w.defect he.2.1 he.1 he.2.2
    (w.size h hv.2.1 hn ap k) (smooth_frame _ _)

theorem RowControl.step (w : RowControl (oddSide l) b α M ε δ)
    (h : q.paid α M) (hv : (A,V) ∈ regularBlock m (oddSide l) ε)
    (hn : Real.exp (-(α/2)*((m*oddSide l:ℕ):ℝ)) ≤ ε)
    (hz : ‖z-1‖ ≤ δ) (ap aq : Fin 4 → Bool) (k : ℕ) :
    0 < stepRoot q V A k z ap ∧ 0 < stepRoot q V A k z aq ∧
    |Real.log (stepRoot q V A k z ap) - Real.log (stepRoot q V A k z aq)| ≤
      pressureChange (oddSide l) m b inverseConstant (projectedChange (M*ε)) := by
  have he : (oddSide l-1)/2 = l := by unfold oddSide; omega
  simp only [stepRoot,he]
  exact (w.data h hv hn hz ap k).spin_pressure (w.data h hv hn hz aq k)
    hz rfl w.change_nonneg (w.change h hv.2.1 hn ap aq k)

theorem stationary_step_bound (hα : 0 < α) (hM : 0 ≤ M) :
    ∃ b τ : ℝ, 0 < b ∧ 0 < τ ∧ ∀ (l : ℕ) (ε : ℝ),
      0 < ε → ε*(oddSide l:ℝ)^56 ≤ τ → ∃ N : ℕ, ∀ m ≥ N, ∀ [NeZero m],
      ∀ p : RowInput (m*oddSide l), p.paid α M → ∀ V : Config (m*oddSide l), ∀ A : Config m,
      (A,V) ∈ regularBlock m (oddSide l) ε → ∀ z : ℂ, ‖z-1‖ ≤ rowCap M ε →
      ∀ (ap aq : Fin 4 → Bool) (k : ℕ),
      0 < stepRoot p V A k z ap ∧ 0 < stepRoot p V A k z aq ∧
        |Real.log (stepRoot p V A k z ap) - Real.log (stepRoot p V A k z aq)| ≤
        pressureChange (oddSide l) m b inverseConstant (projectedChange (M*ε)) := by
  obtain ⟨b,τ,hb,ht,c⟩ := row_threshold hα hM
  refine ⟨b,τ,hb,ht,?_⟩
  intro l ε he hs
  obtain ⟨N,d⟩ := period_threshold hα he
  refine ⟨N,?_⟩
  intro m hm _ p hp V A h z hz ap aq k
  exact (c _ _ he hs).step hp h (d _ (hm.trans (Nat.le_mul_of_pos_right m (NeZero.pos _))))
    hz ap aq k

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.stepRoot
#print axioms XuGap.MagneticGrid.SignedCell.RowControl.data
#print axioms XuGap.MagneticGrid.SignedCell.RowControl.step
#print axioms XuGap.MagneticGrid.SignedCell.stationary_step_bound
