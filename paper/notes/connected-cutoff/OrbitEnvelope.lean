import ForestLaw

/-! # Bounded measurable initial marked vectors on the actual orbit law

The native vector has a discontinuous cutoff. Its image in the physical
coordinates is a continuous function on the closed collar, extended by
zero. A tame mark is enough because the source acts linearly in the mark
and linearly in this image. The resulting envelope is at fixed volume.
-/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.Wilson MeasureTheory
open YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.CF.Dial YM.CF.Phase
open YM.CF.Tulip YM.CF.Rush YM.CF.Peaks YM.CF.Paige YM.CF.Brace YM.CF.Spire
open YM.CF.Scroll YM.CF.Drapes YM.CF.Fir YM.CF.Tenant YM.CF.Skye ConnectedCutoff
open scoped Matrix.Norms.L2Operator Matrix InnerProductSpace
noncomputable section
attribute [local instance] opCStarAlgebra componentOrder
variable {N b B L : Side} {j r : ℕ}
variable {o : Odd L.val} {Y : Pricing j L o (Vault.Thread j)} {δ d e : ℝ}
variable {q : RG.BudgetPoint}

/-- Coordinatewise bounded measurability gives an envelope in a
finite-dimensional normed space. No choice of norm on the Grassmann
algebra enters the estimate. -/
theorem tame_envelope {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] [MeasurableSpace V] [BorelSpace V]
    {f : X → V} (hf : Tame f) : RG.Envelope f := by
  let b := Module.finBasis ℂ V
  have e : f = fun x => ∑ i, b.coord i (f x) • b i := by
    funext x
    exact (b.sum_repr (f x)).symm
  choose C hC using fun i => (hf (b.coord i)).2
  refine ⟨?_,∑ i, C i * ‖b i‖,fun x => ?_⟩
  · rw [e]
    exact Finset.measurable_sum Finset.univ (f := fun i x => b.coord i (f x) • b i)
      (fun i _ => (hf (b.coord i)).1.smul measurable_const)
  · rw [congrFun e x]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hC i x) (norm_nonneg _)

private theorem tame_collar_indicator {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] {t : ℝ} {f : GaugeField (N*2) → V}
    (hf : ContinuousOn f (collar N t)) : Tame ((collar N t).indicator f) := by
  classical
  intro φ
  have he : (fun U => φ ((collar N t).indicator f U)) =
      (collar N t).indicator (fun U => φ (f U)) := by
    funext U
    by_cases h : U ∈ collar N t
    · rw [Set.indicator_of_mem h,Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem h,map_zero]
  have hφ : ContinuousOn (fun U => φ (f U)) (collar N t) :=
    φ.continuous_of_finiteDimensional.comp_continuousOn hf
  have hc := collar_closed N t
  obtain ⟨C,hC⟩ := hc.isCompact.exists_bound_of_continuousOn hφ
  constructor
  · rw [he,← Set.piecewise_eq_indicator]
    exact hφ.measurable_piecewise continuousOn_const hc.measurableSet
  · refine ⟨max C 0,fun U => ?_⟩
    by_cases h : U ∈ collar N t
    · rw [Set.indicator_of_mem h]
      exact (hC U h).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem h,map_zero,norm_zero]
      exact le_max_right _ _

theorem physicalP_collar_continuous (cut : Site N) {t : ℝ} (ht : t ≤ 1/2000) :
    ContinuousOn (fun U => physicalP cut (fermionLinks U)) (collar N t) := by
  have hc : ContinuousOn (fun U => overlap cut (fermionLinks U)) (collar N t) :=
    (overlap_continuous cut).comp links_continuous.continuousOn fun _ hu => collar_regular ht hu
  have hg : ContinuousOn (fun U => onSpin gammaFive * overlap cut (fermionLinks U) +
      (1 - physicalQ N)) (collar N t) := (continuousOn_const.mul hc).add continuousOn_const
  refine hg.congr fun U hu => ?_
  have he := physical_massless cut _ (collar_regular ht hu)
  rw [show massive cut (fermionLinks U) 0 = overlap cut (fermionLinks U) by simp [massive]] at he
  dsimp only
  rw [← he,← mul_assoc,spin_mul,five_sq,spin_one,one_mul,sub_add_cancel]

private theorem continuous_pair_eval {X Y Z W : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
    {s : Set X} {a : X → Y} {b : X → Z} (f : Y → Z → W)
    (hf : Continuous fun p : Y × Z => f p.1 p.2) (ha : ContinuousOn a s) (hb : ContinuousOn b s) :
    ContinuousOn (fun x => f (a x) (b x)) s :=
  hf.comp_continuousOn (ha.prodMk hb)

theorem filled_collar_continuous (cut : Site N) {t : ℝ} (ht : t ≤ 1/2000) :
    ContinuousOn (fun U => filled (physicalP cut (fermionLinks U)) (physicalJ N))
      (collar N t) :=
  continuous_pair_eval (filled (n:=Component N)) filled_cont
    (physicalP_collar_continuous cut ht) (continuousOn_const (c:=physicalJ N))

theorem bareGauge_continuous (clip : RG.Clip) :
    Continuous fun U : GaugeField N => bareGauge clip (portLinks U) := by
  simp only [bare_sum]
  refine continuous_finsetSum _ fun p _ => (flowAction_smooth clip).continuous.comp ?_
  exact Complex.continuous_re.comp (Continuous.matrix_trace
    (continuous_subtype_val.comp (plaquette_continuous p.1 p.2.val.1 p.2.val.2)))

private theorem source_action_tame {X : Type*} [MeasurableSpace X]
    {O : X → Grassmann N} (hO : Tame O) {v : X → Wave (Component N)} (hv : Tame v) :
    Tame fun x => acts (rawSource (physicalJ N) (physicalJ_skew N) (O x)) (v x) := by
  refine hv.apply (L := fun x =>
    (acts (rawSource (physicalJ N) (physicalJ_skew N) (O x))).toLinearMap) ?_
  intro y
  let L : Grassmann N →ₗ[ℂ] Wave (Component N) :=
    { toFun := fun z => acts (rawSource (physicalJ N) (physicalJ_skew N) z) y
      map_add' := by intro z w; rw [map_add,act_add]
      map_smul' := by intro z w; rw [map_smul,act_smul]; rfl }
  exact hO.map L

variable (P : Grasp Y B δ) (clip : RG.Clip) (β : ℝ)
variable {A : Orbit (CSide b B) → Pane (CSide b B)}
variable (hr : Roof (CSide b B) d e r A) (ht : q.threshold ≤ d) (hu : d ≤ e) (he : e ≤ δ)
variable (k : P.roundZ ≤ (CSide b B).val)

include k hr ht he in
theorem coordinates_bareVector (U : GaugeField (Domain b B)) :
    coordinatesL (northZ b B) (opposite (CSide b B))
      (bareVector P clip β q.threshold (portLinks U)) =
    (collar (CSide b B) q.threshold).indicator (fun V =>
      Complex.exp (-((β * bareGauge clip (portLinks V) : ℝ) : ℂ)) •
        filled (physicalP (opposite (CSide b B)) (fermionLinks V)) (physicalJ (CSide b B))) U := by
  classical
  rw [bareVector]
  by_cases h : U ∈ collar (CSide b B) q.threshold
  · have hf := (faceMask_iff U q.threshold).mpr h
    have hg := roof_guard hr ht he (portLinks U) hf
    rw [if_pos hf,Set.indicator_of_mem h,map_smul]
    exact congrArg (fun x => Complex.exp (-((β * bareGauge clip (portLinks U) : ℝ) : ℂ)) • x)
      (coordinates_changeM P U k hg (opposite _))
  · have hf := mt (faceMask_iff U q.threshold).mp h
    rw [if_neg hf,Set.indicator_of_notMem h,map_zero]

include k hr ht hu he

theorem initialMark_tame {O : GaugeField (Domain b B) → Grassmann (CSide b B)} (hO : Tame O) :
    Tame (initialMark P clip β q.threshold O) := by
  have hs : q.threshold ≤ 1/2000 :=
    ((ht.trans hu).trans he).trans (by linarith only [P.baseY.2.1])
  have hc : Continuous fun U : GaugeField (Domain b B) =>
      Complex.exp (-((β * bareGauge clip (portLinks U) : ℝ) : ℂ)) :=
    Complex.continuous_exp.comp
      (Complex.continuous_ofReal.comp (continuous_const.mul (bareGauge_continuous clip))).neg
  have hv : Tame fun U : GaugeField (Domain b B) =>
      coordinatesL (northZ b B) (opposite (CSide b B))
        (bareVector P clip β q.threshold (portLinks U)) := by
    simp_rw [coordinates_bareVector P clip β hr ht he k]
    exact tame_collar_indicator (hc.continuousOn.smul
      (filled_collar_continuous (opposite (CSide b B)) hs))
  exact (source_action_tame hO hv).map
    (coordinatesL (northZ b B) (opposite (CSide b B))).adjoint.toLinearMap

theorem orbitMark_envelope {O : GaugeField (Domain b B) → Grassmann (CSide b B)} (hO : Tame O) :
    RG.Envelope (orbitMark P clip β O q.threshold) := by
  have hv := tame_envelope (initialMark_tame P clip β hr ht hu he k hO)
  obtain ⟨C,hC⟩ := hv.cost
  exact ⟨hv.meas.comp (read_links_preserve (CSide b B)).measurable,C,fun u => hC (readLinks u)⟩

end
end Paper.Occupied
