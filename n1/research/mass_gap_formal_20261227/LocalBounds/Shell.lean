import LocalBounds.Transport
import LocalBounds.Canonical

/-!
# The two low passes on a single spectral chart

Test the L² identities against arbitrary vectors before interchanging
the two integrals. No evaluation functional on L² is used. The
amplitude space can be incomplete. The cutoff operator on the
complement of the band is the identity for both translations.
-/
noncomputable section
open MeasureTheory Filter Set Topology Classical
open scoped InnerProductSpace
namespace XuGap
open Spectral Compose

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000
variable {Z Y : Type*} [MeasurableSpace Z] {μ : Measure Z} [SigmaFinite μ]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

theorem Compose.integral_read {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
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
  have swap : Integrable (Function.uncurry (fun x z => f x z * t z)) (volume.prod μ) := by
    refine (hb.mul_prod tj.norm).mono'
      (hm.aestronglyMeasurable.mul (tj.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)) ?_
    filter_upwards with z
    change ‖f z.1 z.2 * t z.2‖ ≤ b z.1 * ‖t z.2‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (bound _ _) (norm_nonneg _)
  have h (x : Spacetime) : ⟪u,W (F x)⟫_ℂ = ∫ z, f x z * t z ∂μ := by
    rw [L2.inner_def]
    exact integral_congr_ae ((read x).mono fun z hz => by dsimp only; rw [hz,inner_smul_right])
  have left : ⟪u,W (∫ x, F x)⟫_ℂ = ∫ x, ⟪u,W (F x)⟫_ℂ :=
    (((innerSL ℂ u).comp W).integral_comp_comm hi).symm
  rw [left]
  simp_rw [h]
  rw [integral_integral_swap swap,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [lp.coeFn_toLp] with z hz
  rw [hz,integral_mul_const]
  exact (inner_smul_right _ _ _).symm

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace X] {η : Measure X} {S : Model H η} {E : ℝ}
    {W : H →L[ℂ] Lp Y 2 μ} {k : Z → Four}

def Compose.wave (E : ℝ) (x : Spacetime) (p : Four) : ℂ :=
  if p.1 ≤ E then Spectral.phase (Spectral.split x) p else 1

private theorem joint_phase (E : ℝ) :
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

omit [SigmaFinite μ] [CompleteSpace H] in
theorem Compose.translation_value (link : intertwines S W k) (E : ℝ)
    (x : Spacetime) (v : H) :
    ∀ᵐ z ∂μ, W (S.L E (Spectral.split x) v) z = wave E x (k z) • W v z := by
  have hm : Measurable (wave E x) :=
    (joint_phase E).comp (measurable_const.prodMk measurable_id)
  exact transport link hm (S.L_apply _ _ v)

def Compose.lowProfile (f : LowPass) (E r : ℝ) (p : Four) : ℂ :=
  ∫ x, f.f x * wave E (r • x) p

theorem Compose.low_value (link : intertwines S W k) (hk : Measurable k)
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
    (f.cont.measurable.comp measurable_fst).mul ((joint_phase E).comp
      ((measurable_const.smul measurable_fst).prodMk (hk.comp measurable_snd)))
  have bound (x : Spacetime) (z : Z) : ‖g x z‖ ≤ ‖f.f x‖ := by
    unfold g
    rw [norm_mul]
    unfold wave
    split
    · rw [Spectral.phase,Complex.norm_exp_ofReal_mul_I,mul_one]
    · simp
  refine integral_read (W.comp (ContinuousLinearMap.apply ℂ H Ω)) hi (W (A Ω))
    hm f.integrable.norm bound ?_
  intro x
  change ∀ᵐ z ∂μ, W ((f.f x • (B.tr E).orbit A (r • x)) Ω) z = g x z • W (A Ω) z
  rw [ContinuousLinearMap.smul_apply,Translations.orbit,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,fix,map_smul]
  filter_upwards [Lp.coeFn_smul (f.f x) (W ((B.tr E).L (r • x) (A Ω))),
    translation_value link E (r • x) (A Ω)] with z a b
  change W ((B.tr E).L (r • x) (A Ω)) z = _ at b
  rw [a,Pi.smul_apply,b,smul_smul]

def Compose.shellProfile (E : ℝ) (n : ℕ) (p : Four) :=
  lowProfile (D12.testCut true) E (shellRadius E n) p -
    lowProfile (D12.testCut true) E (shellRadius E (n+1)) p

theorem Compose.shell_value (link : intertwines S W k) (hk : Measurable k)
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
    low_value link hk B fix f (r n) A,low_value link hk B fix f (r (n+1)) A] with z a b c
  change W (v n) z = _ at b
  change W (v (n+1)) z = _ at c
  rw [a,Pi.sub_apply,b,c,← sub_smul]
  rfl

#print axioms XuGap.Compose.integral_read
#print axioms XuGap.Compose.translation_value
#print axioms XuGap.Compose.low_value
#print axioms XuGap.Compose.shell_value
end XuGap
