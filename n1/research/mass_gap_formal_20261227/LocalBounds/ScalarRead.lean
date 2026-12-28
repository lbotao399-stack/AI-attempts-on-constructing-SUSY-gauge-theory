import LocalBounds.ConeRead

/-!
# Filtered current values on spectral charts of arbitrary measure

The only interchange of two integrals in Shell is localized to the
support of the scalar L¹ pairing against an arbitrary L² vector.
This restriction is sigma finite even when the original chart is not.
The low and shell calculations then use the same bounded multipliers.
-/
noncomputable section
open MeasureTheory Filter Set Topology Classical
open scoped InnerProductSpace
namespace XuGap
open Spectral Compose

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000
variable {Z Y : Type*} [MeasurableSpace Z] {μ : Measure Z}
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

theorem Compose.integrable_support {t : Z → ℂ} (mt : Measurable t) (tj : Integrable t μ) :
    SigmaFinite (μ.restrict (Function.support t)) := by
  obtain ⟨u,_,hu,hl⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  let sets (n : ℕ) := {z | t z = 0 ∨ u n ≤ ‖t z‖}
  refine ⟨⟨⟨sets,fun _ => trivial,?_,?_⟩⟩⟩
  · intro n
    have hs : MeasurableSet (Function.support t) := (mt (measurableSet_singleton 0)).compl
    rw [Measure.restrict_apply' hs]
    refine lt_of_le_of_lt (measure_mono ?_) (tj.measure_norm_ge_lt_top (hu n))
    intro z h
    exact h.1.resolve_left h.2
  · apply eq_univ_of_forall
    intro z
    by_cases hz : t z = 0
    · exact mem_iUnion.mpr ⟨0,Or.inl hz⟩
    obtain ⟨n,hn⟩ := ((tendsto_order.mp hl).2 _ (norm_pos_iff.mpr hz)).exists
    exact mem_iUnion.mpr ⟨n,Or.inr hn.le⟩

theorem Compose.supported_integral_read {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] (W : V →L[ℂ] Lp Y 2 μ)
    {F : Spacetime → V} (hi : Integrable F) (v : Lp Y 2 μ)
    {f : Spacetime → Z → ℂ} (hm : Measurable (Function.uncurry f))
    {b : Spacetime → ℝ} (hb : Integrable b) (bound : ∀ x z, ‖f x z‖ ≤ b x)
    (read : ∀ x, ∀ᵐ z ∂μ, W (F x) z = f x z • v z) :
    ∀ᵐ z ∂μ, W (∫ x, F x) z = (∫ x, f x z) • v z := by
  let y (z : Z) := (∫ x, f x z) • v z
  have inside : StronglyMeasurable (fun z => ∫ x, f x z) := by
    apply StronglyMeasurable.integral_prod_right
    exact (hm.comp measurable_swap).stronglyMeasurable
  have lp : MemLp y 2 μ := by
    refine (Lp.memLp v).of_le_mul (c := ∫ x, b x)
      (inside.aestronglyMeasurable.smul (Lp.memLp v).1) ?_
    filter_upwards with z
    unfold y
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right
      (norm_integral_le_of_norm_le hb (ae_of_all _ (fun x => bound x z))) (norm_nonneg _)
  suffices W (∫ x, F x) = lp.toLp y by
    rw [this]
    exact lp.coeFn_toLp
  apply ext_inner_left ℂ
  intro u
  let t (z : Z) := ⟪u z,v z⟫_ℂ
  have tj : Integrable t μ := L2.integrable_inner _ _
  let σ := μ.restrict (Function.support t)
  have mt : Measurable t :=
    ((Lp.stronglyMeasurable u).inner (𝕜 := ℂ) (Lp.stronglyMeasurable v)).measurable
  letI : SigmaFinite σ := integrable_support mt tj
  have hσ : Integrable t σ := tj.integrableOn
  have swap : Integrable (Function.uncurry (fun x z => f x z * t z)) (volume.prod σ) := by
    refine (hb.mul_prod hσ.norm).mono'
      (hm.aestronglyMeasurable.mul (hσ.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)) ?_
    filter_upwards with z
    change ‖f z.1 z.2 * t z.2‖ ≤ b z.1 * ‖t z.2‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (bound _ _) (norm_nonneg _)
  have h (x : Spacetime) : ⟪u,W (F x)⟫_ℂ = ∫ z, f x z * t z ∂σ := by
    rw [show σ = μ.restrict (Function.support t) from rfl,
      setIntegral_eq_integral_of_forall_compl_eq_zero (by
        intro z hz
        rw [not_ne_iff.mp hz,mul_zero])]
    rw [L2.inner_def]
    exact integral_congr_ae ((read x).mono fun z hz => by dsimp only; rw [hz,inner_smul_right])
  have left : ⟪u,W (∫ x, F x)⟫_ℂ = ∫ x, ⟪u,W (F x)⟫_ℂ :=
    (((innerSL ℂ u).comp W).integral_comp_comm hi).symm
  rw [left]
  simp_rw [h]
  rw [integral_integral_swap swap,L2.inner_def,
    show σ = μ.restrict (Function.support t) from rfl,
    setIntegral_eq_integral_of_forall_compl_eq_zero (by
      intro z hz
      simp [not_ne_iff.mp hz])]
  apply integral_congr_ae
  filter_upwards [lp.coeFn_toLp] with z hz
  rw [hz,integral_mul_const]
  exact (inner_smul_right _ _ _).symm

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace X] {η : Measure X} {S : Model H η} {E : ℝ}
    {W : H →L[ℂ] Lp Y 2 μ} {k : Z → Four}

theorem Compose.joint_wave (E : ℝ) :
    Measurable (Function.uncurry (wave E)) := by
  have hc : Continuous (fun p : Spacetime × Four =>
      Spectral.phase (Spectral.split p.1) p.2) := by
    change Continuous (fun p : Spacetime × Four => Complex.exp
      (((p.2.1 * (Spectral.split p.1).1 + ⟪(Spectral.split p.1).2,p.2.2⟫_ℝ : ℝ):ℂ) * Complex.I))
    have c : Continuous (fun p : Spacetime × Four => Spectral.split p.1) :=
      Spectral.split.continuous.comp continuous_fst
    exact ((Complex.continuous_ofReal.comp
      ((continuous_snd.fst.mul c.fst).add (c.snd.inner continuous_snd.snd))).mul
        continuous_const).cexp
  exact Measurable.ite (measurableSet_le measurable_snd.fst measurable_const)
    hc.measurable measurable_const

theorem Compose.low_profile_measurable (f : LowPass) (E r : ℝ) :
    Measurable (lowProfile f E r) := by
  apply StronglyMeasurable.measurable
  unfold lowProfile
  apply StronglyMeasurable.integral_prod_right
  exact ((f.cont.measurable.comp measurable_snd).mul ((joint_wave E).comp
    ((measurable_const.smul measurable_snd).prodMk measurable_fst))).stronglyMeasurable

theorem Compose.read_profile_measurable (E : ℝ) (n : ℕ) :
    Measurable (readProfile E n) :=
  Measurable.ite (measurableSet_le measurable_fst measurable_const)
    ((low_profile_measurable _ _ _).sub (low_profile_measurable _ _ _)) measurable_const

theorem Compose.supported_low (link : intertwines S W k) (hk : Measurable k)
    (B : Boosts S) {Ω : H} (fix : ∀ x, (B.tr E).R x Ω = Ω)
    (f : LowPass) (r : ℝ) (A : D2.Op H) :
    ∀ᵐ z ∂μ, W (D1.filterOp (B.tr E) f r A Ω) z = lowProfile f E r (k z) • W (A Ω) z := by
  let F (x : Spacetime) := f.f x • (B.tr E).orbit A (r • x)
  have hi : Integrable F :=
    scaled_integrable (A := fun x => (B.tr E).orbit A (r • x)) f.integrable
      (((B.tr E).differentiable A).continuous.comp (continuous_const.smul continuous_id))
      (fun _ => (B.tr E).bound A _)
  let g (x : Spacetime) (z : Z) := f.f x * wave E (r • x) (k z)
  have hm : Measurable (Function.uncurry g) :=
    (f.cont.measurable.comp measurable_fst).mul ((joint_wave E).comp
      ((measurable_const.smul measurable_fst).prodMk (hk.comp measurable_snd)))
  have bound (x : Spacetime) (z : Z) : ‖g x z‖ ≤ ‖f.f x‖ := by
    unfold g
    rw [norm_mul]
    unfold wave
    split
    · rw [Spectral.phase,Complex.norm_exp_ofReal_mul_I,mul_one]
    · simp
  refine supported_integral_read (W.comp (ContinuousLinearMap.apply ℂ H Ω)) hi (W (A Ω))
    hm f.integrable.norm bound ?_
  intro x
  change ∀ᵐ z ∂μ, W ((f.f x • (B.tr E).orbit A (r • x)) Ω) z = g x z • W (A Ω) z
  rw [ContinuousLinearMap.smul_apply,Translations.orbit,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,fix,map_smul]
  filter_upwards [Lp.coeFn_smul (f.f x) (W ((B.tr E).L (r • x) (A Ω))),
    translation_value link E (r • x) (A Ω)] with z a b
  change W ((B.tr E).L (r • x) (A Ω)) z = _ at b
  rw [a,Pi.smul_apply,b,smul_smul]

theorem Compose.supported_shell (link : intertwines S W k) (hk : Measurable k)
    (B : Boosts S) {Ω : H} (fix : ∀ x, (B.tr E).R x Ω = Ω)
    (n : ℕ) (A : D2.Op H) :
    ∀ᵐ z ∂μ, W (D12.bandFilter (B.tr E) true E n A Ω) z =
      shellProfile E n (k z) • W (A Ω) z := by
  let r (j : ℕ) := shellRadius E j
  let f := D12.testCut true
  let v (j : ℕ) := D1.filterOp (B.tr E) f (r j) A Ω
  change ∀ᵐ z ∂μ, W (v n - v (n+1)) z = _
  rw [map_sub]
  filter_upwards [Lp.coeFn_sub (W (v n)) (W (v (n+1))),
    supported_low link hk B fix f (r n) A,supported_low link hk B fix f (r (n+1)) A] with z a b c
  change W (v n) z = _ at b
  change W (v (n+1)) z = _ at c
  rw [a,Pi.sub_apply,b,c,← sub_smul]
  rfl


open D12.Canonical
open Continuum (Fields Sector Motion Generators Charges Currents hookTests Packet)
variable {Λ V τ : Type*} [AddCommGroup V] [Module ℂ V]
    {U : Submodule ℂ H} {s : Continuum.Sector U} {m : Motion s} {g : Generators m}
    {φ : Fields m hookTests Λ} {q : Charges g φ.grade}
    {M : PointMultiplet q.physical V τ}
theorem Compose.supported_current (C : Currents φ) (a : Packet)
    {encode : Hook.S → τ} {T : D1.Vec → D1.Vec → V}
    (raw : PhysicalHook.Primaries M C encode T)
    (B : Boosts S) (agree : ∀ t, 0 < t → m.tr t = B.tr t)
    (link : intertwines S W k) (hk : Measurable k)
    (read : ℝ → V →ₗ[ℂ] D2.Op H)
    {he : 0 < E} (F : D1.RealSmears M q.cut he.le)
    (same : F.read = read E) (test : ∀ n, F.test n = encode (a.probe hookTests n))
    (n : ℕ) (w : D2.Dir) :
    ∀ᵐ z ∂μ, W ((family M q.cut read m.tr true n E).U w s.Ω) z =
      readProfile E n (k z) • D2.amplitude (axialAmp C W k z) w := by
  have action := full_action B agree
  have cut (t : ℝ) (ht : 0 < t) := physical_cut g B action ht.le
  let A (b : D1.Vec) := D12.bandFilter (m.tr E) true E n (read E (D1.J M b))
  have h (i : Fin 4) : ∀ᵐ z ∂μ, W (D1.cart A i s.Ω) z =
      readProfile E n (k z) • axialAmp C W k z (Hook.e i) := by
    unfold A
    rw [← cart_map,← cart_map,agree _ he,← same,axial_band (he := he) C a raw F test]
    filter_upwards [supported_shell link hk B (right_fixed g B action he)
      n (Hook.sg i • (φ.point (C.axial i)).block E),axial_value C link cut he i] with z hz hi
    refine hz.trans ?_
    change shellProfile E n (k z) • W (axialColumn C i E) z = _
    rw [hi]
    by_cases b : (k z).1 ≤ E <;> simp [readProfile,b]
  filter_upwards [assemble W A s.Ω
    (f := fun z i => readProfile E n (k z) • axialAmp C W k z (Hook.e i)) h w] with z hz
  refine hz.trans ?_
  rw [← sum_amplitude,Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

#print axioms XuGap.Compose.integrable_support
#print axioms XuGap.Compose.supported_integral_read
#print axioms XuGap.Compose.joint_wave
#print axioms XuGap.Compose.low_profile_measurable
#print axioms XuGap.Compose.read_profile_measurable
#print axioms XuGap.Compose.supported_low
#print axioms XuGap.Compose.supported_shell
#print axioms XuGap.Compose.supported_current
end XuGap
