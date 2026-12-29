import XuGap.Sprint12PhysicalJoint

/-!
# Disintegration of the full half-power domain, including infinite energy

At the spectral level the L² requirement on the four output sections can
be replaced by one scalar integrability test. Only the zero section,
distances and the four bounded cut actions enter the proof.
-/
noncomputable section
open Filter Topology MeasureTheory
open scoped ENNReal NNReal
namespace XuGap.Sprint12
variable {Λ : Type*} [MeasurableSpace Λ] {μ : Measure Λ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {E : Λ → Type*} [∀ a, NormedAddCommGroup (E a)] [∀ a, InnerProductSpace ℂ (E a)]
  (J : Sections μ H E) (h0 : ∀ᵐ a ∂μ, J.read 0 a = 0)

omit [InnerProductSpace ℂ H] [∀ a, InnerProductSpace ℂ (E a)] in
include h0 in
theorem sectionSquares (x : H) :
    AEMeasurable (fun a => ‖J.read x a‖ₑ ^ 2) μ ∧
    (∫⁻ a, ‖J.read x a‖ₑ ^ 2 ∂μ) = ‖x‖ₑ ^ 2 := by
  let d := fun a => dist (J.read x a) (J.read 0 a)
  have eq : (fun a => ‖d a‖ₑ ^ 2) =ᵐ[μ] (fun a => ‖J.read x a‖ₑ ^ 2) := by
    filter_upwards [h0] with a ha
    simp only [d,ha,dist_zero_right,enorm_norm]
  refine ⟨((J.meas x 0).aemeasurable.enorm.pow_const 2).congr eq, ?_⟩
  rw [← lintegral_congr_ae eq]
  have h := eLpNorm_nnreal_pow_eq_lintegral (f := d) (μ := μ) (by norm_num : (2:ℝ≥0) ≠ 0)
  norm_num [ENNReal.rpow_two] at h
  rw [← h]
  unfold d
  rw [J.metric,dist_zero_right,ofReal_norm_eq_enorm]

variable {D : Submodule ℂ H} (A : Superalgebra D) {P : ℝ → H →L[ℂ] H}
  (r : EnergyCut (A.P 0) P)

theorem ennCut (x : H) (n : ℕ) :
    ENNReal.ofReal (cutEnergy A r x n) =
      ENNReal.ofReal (1/8) * ∑ k, ‖(realQ A k (cut r n x) : H)‖ₑ ^ 2 := by
  have eq : cutEnergy A r x n =
      1/8 * ∑ k, ‖(realQ A k (cut r n x) : H)‖^2 := by
    simp only [Submodule.norm_coe,coreCost,cutEnergy]
    ring
  rw [eq, ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  simp_rw [fun z : H => ENNReal.ofReal_pow (norm_nonneg z) 2,ofReal_norm_eq_enorm]

variable (T : JointSpectrum H) (S : Superalgebra T.resolution.smooth)
  (g : IsTranslationGenerator T 0 (S.P 0))
  (t : (a : Λ) → JointSpectrum (E a))
  (s : (a : Λ) → Superalgebra (t a).resolution.smooth)
  (e : ∀ a, IsTranslationGenerator (t a) 0 ((s a).P 0))
  (f : ∀ k, CutRead J S g.cutoff s (fun a => (e a).cutoff)
    (realQ S k) (fun a => realQ (s a) k))

theorem cutMono (x : H) : Monotone (fun n => ENNReal.ofReal (cutEnergy S g.cutoff x n)) := by
  intro n m h
  dsimp only
  rw [cutMoment T S g,cutMoment T S g,← T.spectral,← T.spectral]
  exact lintegral_mono_set (fun p hp =>
    le_trans (show p.1 ≤ (n:ℝ) from hp) (Nat.cast_le.mpr h))

include f h0

theorem integrateCut (x : H) (n : ℕ) :
    AEMeasurable (fun a => ENNReal.ofReal
      (cutEnergy (s a) (e a).cutoff (J.read x a) n)) μ ∧
    (∫⁻ a, ENNReal.ofReal (cutEnergy (s a) (e a).cutoff (J.read x a) n) ∂μ) =
      ENNReal.ofReal (cutEnergy S g.cutoff x n) := by
  let z := fun k => (realQ S k (cut g.cutoff n x) : H)
  let w := fun k a => ‖J.read (z k) a‖ₑ ^ 2
  have hm (k) : AEMeasurable (w k) μ := (sectionSquares J h0 (z k)).1
  have eq : (fun a => ENNReal.ofReal (1/8) * ∑ k, w k a) =ᵐ[μ]
      (fun a => ENNReal.ofReal (cutEnergy (s a) (e a).cutoff (J.read x a) n)) := by
    have ha := ae_all_iff.mpr (fun k => (f k).action n x)
    filter_upwards [ha] with a h
    rw [ennCut]
    unfold w z
    simp_rw [h]
  constructor
  · exact (aemeasurable_const.mul (Finset.aemeasurable_sum Finset.univ
      (fun k _ => hm k))).congr eq
  rw [← lintegral_congr_ae eq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finset_sum' _ (fun k _ => hm k), ennCut]
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun k _ => (sectionSquares J h0 (z k)).2)

/-- Equality in the extended nonnegative reals. This is valid even before
either side has been shown finite. -/
theorem integrateMoment (x : H) :
    AEMeasurable (fun a => moment (t a) (J.read x a)) μ ∧
    moment T x = ∫⁻ a, moment (t a) (J.read x a) ∂μ := by
  let m := fun n a => ENNReal.ofReal (cutEnergy (s a) (e a).cutoff (J.read x a) n)
  have hm (n) : AEMeasurable (m n) μ := (integrateCut J h0 T S g t s e f x n).1
  have he (a) : moment (t a) (J.read x a) = ⨆ n, m n a :=
    moment_eq (t a) (s a) (e a) (J.read x a)
  simp_rw [he]
  refine ⟨AEMeasurable.iSup hm, ?_⟩
  rw [moment_eq T S g, lintegral_iSup' hm (Eventually.of_forall fun a =>
    cutMono (t a) (s a) (e a) (J.read x a))]
  exact iSup_congr fun n => (integrateCut J h0 T S g t s e f x n).2.symm

theorem integralDomain [CompleteSpace H] [∀ a, CompleteSpace (E a)] (x : H) :
    x ∈ (half T).domain ↔
      (∀ᵐ a ∂μ, J.read x a ∈ (half (t a)).domain) ∧
      (∫⁻ a, moment (t a) (J.read x a) ∂μ) ≠ ⊤ := by
  obtain ⟨hm,he⟩ := integrateMoment J h0 T S g t s e f x
  rw [(commonDomain T S g x).2.2,he]
  refine ⟨fun h => ⟨?_,h⟩,fun h => h.2⟩
  filter_upwards [ae_lt_top' hm h] with a ha
  exact ((commonDomain (t a) (s a) (e a) _).2.2).mpr ha.ne

omit f
variable [CompleteSpace H] [∀ a, CompleteSpace (E a)] {V : Type*} [AddCommGroup V] [Module ℂ V]
  (L : V →ₗ[ℂ] T.resolution.smooth) (F : V → Index → H)
  (matchWord : ∀ w k, F w k = (realQ S k (L w) : H))
  (approx : ∀ x : T.resolution.smooth, ∃ u : ℕ → LinearMap.range L,
    Tendsto (fun n : ℕ => T.resolution.pieces.p 2 ((u n).val - x)) atTop (𝓝 0))
  (test : ∀ w, ∀ᵐ a ∂μ, column (s a) (J.read (L w) a) (fun k => J.read (F w k) a))
  (projs : ∀ (n : ℕ) (x : H), ∀ᵐ a ∂μ, J.read (T.cut n x) a = (t a).cut n (J.read x a))

include e g matchWord approx test projs in
/-- The common domain of the joint closure of the measured words is the
finite integral of the original fibre first moments. -/
theorem rawIntegralDomain (x : H) :
    (∃ y, (x,y) ∈ closure (Set.range fun w => ((L w : H), F w))) ↔
      (∀ᵐ a ∂μ, J.read x a ∈ (half (t a)).domain) ∧
      (∫⁻ a, moment (t a) (J.read x a) ∂μ) ≠ ⊤ := by
  have h := cutReadOfWords J T S g s (fun a => (e a).cutoff) L F matchWord approx test projs
  rw [← integralDomain J h0 T S g t s e h, halfDomain T S g, ← columnDomain S g.cutoff]
  exact exists_congr fun y => wordGraph T S g L F matchWord approx x y

end XuGap.Sprint12

#print axioms XuGap.Sprint12.sectionSquares
#print axioms XuGap.Sprint12.ennCut
#print axioms XuGap.Sprint12.cutMono
#print axioms XuGap.Sprint12.integrateCut
#print axioms XuGap.Sprint12.integrateMoment
#print axioms XuGap.Sprint12.integralDomain
#print axioms XuGap.Sprint12.rawIntegralDomain
