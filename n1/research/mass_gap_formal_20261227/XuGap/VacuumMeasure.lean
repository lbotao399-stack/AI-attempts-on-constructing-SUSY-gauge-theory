import XuGap.VacuumEvents

/-!
# Gluing the spectral measures without an ultraviolet cutoff on the point field
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap

variable {H L ι V τ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Group L] [TopologicalSpace L] [AddCommGroup V] [Module ℂ V]
    {S : JointSpectrum H} {X : ContinuumSector S L ι}
    {F : PointMultiplet X.fields.susy V τ} (a : MultipletLabels X F)
    {E : ℝ}

def energySlice (n : ℕ) := {k : Momentum | ⌈k 0⌉₊ = n}

theorem energySlice_measurable (n : ℕ) : MeasurableSet (energySlice n) := by
  have h : Monotone (fun t : ℝ => ⌈t⌉₊) := fun _ _ e => Nat.ceil_mono e
  exact (measurableSet_singleton n).preimage
    (h.measurable.comp (EuclideanSpace.proj 0 : Momentum →L[ℝ] ℝ).continuous.measurable)

theorem energySlice_below (n : ℕ) : energySlice n ⊆ belowEnergy n := by
  intro k hk
  change ⌈k 0⌉₊ = n at hk
  subst n
  exact Nat.le_ceil (k 0)

theorem energySlice_union (s : Set Momentum) : (⋃ n, s ∩ energySlice n) = s := by
  ext k
  simp only [mem_iUnion,mem_inter_iff,energySlice,mem_setOf_eq,exists_and_left,exists_eq',
    and_true]

theorem energySlice_disjoint (s : Set Momentum) :
    Pairwise (fun i j => Disjoint (s ∩ energySlice i) (s ∩ energySlice j)) := by
  intro i j h
  apply disjoint_left.mpr
  exact fun k a b => h ((show ⌈k 0⌉₊ = i from a.2).symm.trans b.2)

def MultipletLabels.spectral (v : V) : Measure Momentum :=
  Measure.sum (fun n : ℕ => (S.fourMeasure (a.vector n v)).restrict (energySlice n))

theorem MultipletLabels.spectral_below (he : 0 ≤ E) {s : Set Momentum}
    (hs : MeasurableSet s) (hb : s ⊆ belowEnergy E) (v : V) :
    a.spectral v s = S.fourMeasure (a.vector E v) s := by
  have h := measure_iUnion (μ := S.fourMeasure (a.vector E v))
    (energySlice_disjoint s) (fun n => hs.inter (energySlice_measurable n))
  rw [energySlice_union] at h
  rw [MultipletLabels.spectral,Measure.sum_apply _ hs,h]
  apply tsum_congr
  intro n
  rw [Measure.restrict_apply hs]
  exact a.event_eq (Nat.cast_nonneg n) he (hs.inter (energySlice_measurable _))
    (fun _ hy => energySlice_below _ hy.2) (fun _ hy => hb hy.1) v

theorem MultipletLabels.spectral_cut (he : 0 ≤ E) (v : V) :
    (a.spectral v).restrict (belowEnergy E) = S.fourMeasure (a.vector E v) := by
  ext s hs
  rw [Measure.restrict_apply hs,a.spectral_below he (hs.inter (belowEnergy_measurable _))
    inter_subset_right,S.four_event (hs.inter (belowEnergy_measurable E)),S.four_event hs,
    ← S.select_cut hs,ContinuousLinearMap.mul_apply,a.vector_cut he le_rfl]

theorem belowEnergy_ball (k : Momentum) {r : ℝ} (hr : r ≤ 1) :
    closedBall k r ⊆ belowEnergy (‖k‖+1) := by
  intro t ht
  have h : ‖t‖ ≤ ‖k‖ + dist t k := by
    rw [add_comm,dist_eq_norm]
    simpa using norm_add_le (t-k) k
  have j := PiLp.norm_apply_le t 0
  rw [Real.norm_eq_abs] at j
  exact (le_abs_self _).trans (j.trans (h.trans
    (by linarith [(mem_closedBall.mp ht).trans hr])))

instance MultipletLabels.spectral_locally_finite (v : V) :
    IsLocallyFiniteMeasure (a.spectral v) where
  finiteAtNhds k := by
    refine ⟨closedBall k 1,closedBall_mem_nhds k zero_lt_one,?_⟩
    rw [a.spectral_below (by positivity : 0 ≤ ‖k‖ + 1) measurableSet_closedBall
      (belowEnergy_ball k le_rfl),S.four_event measurableSet_closedBall]
    exact ENNReal.ofReal_lt_top

#print axioms XuGap.energySlice_measurable
#print axioms XuGap.energySlice_below
#print axioms XuGap.energySlice_union
#print axioms XuGap.energySlice_disjoint
#print axioms XuGap.MultipletLabels.spectral_below
#print axioms XuGap.MultipletLabels.spectral_cut
#print axioms XuGap.belowEnergy_ball

end XuGap
