import GoldBound

/-! # Continuous representatives after at least one native block

Each tame microscopic observable is represented exactly at the retained
gauge level. This construction allows the representatives to vary with depth.
-/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.CF.Vale YM.Lattice YM.Wilson MeasureTheory Filter ConnectedCutoff
open YM.CF.Cube YM.CF.Skye YM.CF.Scree
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

private theorem meas_density {X Y Z : Type}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {f : X × Y → ℝ} (hf : Measurable f) (y : Y) :
    Measurable (fun t : X × Z => f (t.1,y)) :=
  hf.comp (measurable_fst.prodMk measurable_const)

private theorem continuous_mixture {ι X : Type} [Fintype ι] [TopologicalSpace X]
    (a : ι → ℝ) (q : ι → X) (w : X → X → ℝ)
    (hw : Continuous fun y : X × X => w y.1 y.2) :
    Continuous (fun V => ∑ t, a t * w (q t) V) := by
  refine continuous_finsetSum _ fun t _ => continuous_const.mul ?_
  exact hw.comp ((show Continuous (fun _ : X => q t) from continuous_const).prodMk continuous_id)

private theorem density_second {H : Gauge} {a b : Side} (T : RG.StepData a b)
    (β : ℝ) (U : Config H b) : Continuous (fun V : Config H a => T.density β U V) :=
  continuous_mixture (T.likelihood U) (T.prediction U) (T.noise β) (T.noise_cont β)

theorem pushContraction_continuous {a b : Side} (T : RG.StepData (More a) (More b))
    (β : ℝ) (hp : T.IsKernel β SU.group) {f : Orbit b → ℂ} (hf : Integrable f (city _)) :
    Continuous (fun V : Pane a => ∫ u : Orbit b, T.density β u.1 V • f u ∂city _) := by
  obtain ⟨C,hC⟩ := hp.bound
  apply continuous_of_dominated (bound:=fun u => C * ‖f u‖)
  · intro V
    exact (meas_density (Z:=Ids b) hp.meas V).aestronglyMeasurable.smul hf.aestronglyMeasurable
  · intro V
    refine ae_of_all _ fun u => ?_
    rw [norm_smul,Real.norm_of_nonneg (hp.positive u.1 V)]
    exact mul_le_mul_of_nonneg_right (hC _ _) (norm_nonneg _)
  · exact hf.norm.const_mul _
  · refine ae_of_all _ fun u => ?_
    have hd := density_second (H:=SU.group) T β u.1
    exact hd.smul (show Continuous (fun _ : Pane a => f u) from continuous_const)

variable {K : Pressure.Teller SU.group} {R : RG.Patch}
    {L : Precision.ChartRatio SU.group} {W : Hom.Postal}
    (G : Gold K R L W) (m B : Side) (β : ℕ → ℝ) (i d : ℕ)

theorem goldPush_continuous (lag : ℕ)
    {f : Orbit (cell m B R.L (i+(d+1))) → ℂ} (hf : Integrable f (city _)) :
    ∃ g : C(GaugeField (cell m B R.L i * 2), ℂ),
      ∀ s, goldPush G m B β i (d+1) lag f s = g (readLinks s) := by
  induction d generalizing lag with
  | zero =>
    have hp : Continuous (portLink : SU2 → SU.E) :=
      Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _
    have hP : Continuous (portLinks (N:=cell m B R.L i * 2)) :=
      continuous_pi fun e => hp.comp (continuous_apply e)
    exact ⟨⟨_,(pushContraction_continuous _ _ (gold_kernel G m B β i lag) hf).comp hP⟩,
      fun _ => rfl⟩
  | succ d ih =>
    exact ih (lag+1) (pushContraction_balance _ _ (gold_kernel G m B β (i+(d+1)) lag) hf).1

theorem sourceBeam_vacuum_nonneg {N : Side} {b : ℝ} {w : SU2 → ℝ} (h : ChiralEntry N b w)
  (u : Orbit N) : 0 ≤ sourceBeam b w (fun _ => 1) u := by
  by_cases he : wilsonWeight b w (readLinks u) = 0
  · simp [sourceBeam,seaDensity,he]
  have hu := (h.admissible (readLinks u) he).1
  unfold sourceBeam seaDensity
  rw [amplitude,map_one,YM.CF.act_one,physical_vacuum _ _ hu]
  exact mul_nonneg (Complex.zero_le_real.mpr (h.nonneg _)) (gluino_nonneg _ _ hu)

variable {b : ℝ} {w : SU2 → ℝ} (h : ChiralEntry (cell m B R.L (i+(d+1))) b w)
include h

theorem retainedBeam_nonzero (s : Orbit (cell m B R.L i)) :
    retainedBeam G m B β i (d+1) b w (fun _ => 1) s ≠ 0 := by
  have hz := (sourceBeam_read h (tame_const 1)).1
  have l := (goldPush_range G m B β i (le_refl _) d 0 hz (sourceBeam_vacuum_nonneg h) s).2
  rw [← (goldPush_balance G m B β i (d+1) 0 hz).2] at l
  have hn := (retainedBeam_expectation G m B β i (d+1) h (tame_const 1)).1
  intro he
  unfold retainedBeam at he
  rw [he,norm_zero,mul_zero] at l
  exact (not_lt.mpr l) (norm_pos_iff.mpr hn)

theorem retainedBeam_continuous
    {O : GaugeField (cell m B R.L (i+(d+1))*2) → Grassmann (cell m B R.L (i+(d+1)))} (ho : Tame O) :
    let Z := retainedBeam G m B β i (d+1) b w (fun _ => 1)
    let Y := retainedBeam G m B β i (d+1) b w O
    ∃ g : C(GaugeField (cell m B R.L i * 2), ℂ),
      (∀ s, g (readLinks s) = Y s / Z s) ∧ (∀ s, Z s * g (readLinks s) = Y s) ∧
      (∫ s, Z s * g (readLinks s) ∂city _) / (∫ s, Z s ∂city _) = expectation b w O := by
  intro Z Y
  obtain ⟨g,hg⟩ := goldPush_continuous G m B β i d 0 (sourceBeam_read h ho).1
  obtain ⟨r,hr⟩ := goldPush_continuous G m B β i d 0 (sourceBeam_read h (tame_const 1)).1
  have hn (U : GaugeField (cell m B R.L i * 2)) : r U ≠ 0 := by
    let u : Orbit (cell m B R.L i) := (portLinks U,Classical.arbitrary _)
    change r (readLinks u) ≠ 0
    rw [← hr]
    exact retainedBeam_nonzero G m B β i d h u
  let F : C(GaugeField (cell m B R.L i * 2), ℂ) :=
    ⟨fun U => g U / r U,g.continuous.div r.continuous hn⟩
  have hf (s : Orbit (cell m B R.L i)) : F (readLinks s) = Y s / Z s :=
    congrArg₂ (· / ·) (hg s).symm (hr s).symm
  have he (s : Orbit (cell m B R.L i)) : Z s * F (readLinks s) = Y s := by
    rw [hf,mul_div_cancel₀ _ (retainedBeam_nonzero G m B β i d h s)]
  refine ⟨F,hf,he,?_⟩
  simp_rw [he]
  exact (retainedBeam_expectation G m B β i (d+1) h ho).2
end
end Paper.Occupied
