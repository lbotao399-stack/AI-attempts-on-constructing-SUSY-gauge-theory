import TargetWardCalibration.ActualFreeWords432
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! Explicit compact smooth profiles for the original free calibration
and nested Ward. Use Mathlib's positive normalized Euclidean bump,
not a separately fitted Separation measure. -/
namespace ChargeCalibration
open GoT LatticeGap MeasureTheory Set Filter Topology Metric
open scoped ContDiff
noncomputable section

def normalizedBumpTest {c : E4} (b : ContDiffBump c) : Test :=
  (HasCompactSupport.comp_left (b.hasCompactSupport_normed (μ := volume))
    (g := Complex.ofRealCLM) (map_zero Complex.ofRealCLM)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff_normed)

/-- Use a real-valued bump (complex scalar embedding) for the actual
profile, preserving its derivative support. -/
def plateauBumpTest {c : E4} (b : ContDiffBump c) : Test :=
  (b.hasCompactSupport.comp_left (g := Complex.ofRealCLM) (map_zero Complex.ofRealCLM)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)

theorem normalizedBumpTest_apply {c : E4} (b : ContDiffBump c) (x : E4) :
    normalizedBumpTest b x = (b.normed volume x : ℂ) := rfl

theorem plateauBumpTest_apply {c : E4} (b : ContDiffBump c) (x : E4) :
    plateauBumpTest b x = (b x : ℂ) := rfl

theorem normalizedBumpTest_support {c : E4} (b : ContDiffBump c) :
    tsupport (normalizedBumpTest b) = closedBall c b.rOut := by
  have h : Function.support (normalizedBumpTest b : E4 → ℂ) =
      Function.support (b.normed volume) := by
    ext x
    simp [normalizedBumpTest_apply,Function.mem_support]
  change closure (Function.support (normalizedBumpTest b : E4 → ℂ)) = _
  rw [h]
  exact b.tsupport_normed_eq

theorem plateauBumpTest_support {c : E4} (b : ContDiffBump c) :
    tsupport (plateauBumpTest b) = closedBall c b.rOut := by
  have h : Function.support (plateauBumpTest b : E4 → ℂ) =
      Function.support (b : E4 → ℝ) := by
    ext x
    simp [plateauBumpTest_apply,Function.mem_support]
  change closure (Function.support (plateauBumpTest b : E4 → ℂ)) = _
  rw [h]
  exact b.tsupport_eq

theorem normalizedBumpTest_integral {c : E4} (b : ContDiffBump c) :
    (∫ x, (normalizedBumpTest b x).re) = 1 := by
  simp only [normalizedBumpTest_apply,Complex.ofReal_re]
  exact b.integral_normed

theorem plateauBumpTest_one {c : E4} (b : ContDiffBump c) {x : E4}
    (hx : x ∈ ball c b.rIn) : plateauBumpTest b x = 1 := by
  rw [plateauBumpTest_apply,b.one_of_mem_closedBall (ball_subset_closedBall hx),Complex.ofReal_one]

/-- Exact shell support of any ordinary directional derivative. The
derivative is zero throughout the open plateau, and outside the
closed support. Both facts apply on neighborhoods before closure. -/
theorem plateauDerivative_support {c : E4} (b : ContDiffBump c) (v : E4) :
    tsupport (fun x => fderiv ℝ (plateauBumpTest b : E4 → ℂ) x v) ⊆
      closedBall c b.rOut ∩ (ball c b.rIn)ᶜ := by
  apply closure_minimal _ (isClosed_closedBall.inter isOpen_ball.isClosed_compl)
  intro x hx
  have hx' : x ∈ tsupport (fun y => fderiv ℝ (plateauBumpTest b : E4 → ℂ) y v) :=
    subset_closure hx
  have hout := tsupport_fderiv_apply_subset ℝ (f := (plateauBumpTest b : E4 → ℂ)) v hx'
  rw [plateauBumpTest_support] at hout
  refine ⟨hout,?_⟩
  intro hin
  have heq : (plateauBumpTest b : E4 → ℂ) =ᶠ[𝓝 x] (fun _ => 1) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hin) fun _ hy => plateauBumpTest_one b hy
  have hd := heq.fderiv_eq (𝕜 := ℝ)
  apply hx
  dsimp only
  rw [hd,fderiv_const_apply,zero_apply]

/-- Concrete relative geometry in base coordinates:
g centered at 10*time, gp at zero, with unit radius. -/
def calibrationCenter : E4 := EuclideanSpace.single 0 10

def calibrationG : ContDiffBump calibrationCenter := ⟨1/2,1,by norm_num,by norm_num⟩
def calibrationGP : ContDiffBump (0:E4) := ⟨1/2,1,by norm_num,by norm_num⟩
def calibrationF2 : ContDiffBump calibrationCenter := ⟨2,3,by norm_num,by norm_num⟩
def calibrationF : ContDiffBump calibrationCenter := ⟨4,5,by norm_num,by norm_num⟩
def calibrationF1 : ContDiffBump calibrationCenter := ⟨6,7,by norm_num,by norm_num⟩

theorem calibrationCenter_coord : calibrationCenter 0 = 10 := by
  simp [calibrationCenter]

theorem calibrationCenter_norm : ‖calibrationCenter‖ = 10 := by
  simp [calibrationCenter]

/-- Positive gap 8 and upper distance 12 follow from these actual
unit-radius supports; the first profile is later as required by testZ. -/
theorem calibration_pair_geometry {x y : E4}
    (hx : x ∈ closedBall calibrationCenter 1) (hy : y ∈ closedBall 0 1) :
    8 ≤ (x-y) 0 ∧ ‖x-y‖ ≤ 12 := by
  have hx' : ‖x-calibrationCenter‖ ≤ 1 := by simpa [Metric.mem_closedBall,dist_eq_norm] using hx
  have hy' : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall,dist_eq_norm] using hy
  have hx0 := (PiLp.norm_apply_le (x-calibrationCenter) 0).trans hx'
  have hy0 := (PiLp.norm_apply_le y 0).trans hy'
  simp only [PiLp.sub_apply,Real.norm_eq_abs,calibrationCenter_coord] at hx0 hy0
  constructor
  · simp only [PiLp.sub_apply]
    rcases abs_le.mp hx0 with ⟨hxl,hxu⟩
    rcases abs_le.mp hy0 with ⟨hyl,hyu⟩
    linarith
  · calc
      ‖x-y‖ = ‖(x-calibrationCenter)+(calibrationCenter-y)‖ := by abel_nf
      _ ≤ ‖x-calibrationCenter‖+‖calibrationCenter-y‖ := norm_add_le _ _
      _ ≤ ‖x-calibrationCenter‖+(‖calibrationCenter‖+‖y‖) := by
        exact add_le_add le_rfl (norm_sub_le _ _)
      _ ≤ 12 := by rw [calibrationCenter_norm]; linarith

def standardFreePair : ActualFreePair where
  g := normalizedBumpTest calibrationG
  gp := normalizedBumpTest calibrationGP
  compact := by constructor <;> rw [HasCompactSupport,normalizedBumpTest_support] <;> exact isCompact_closedBall _ _
  real_g := by intro x; simp [normalizedBumpTest_apply]
  real_gp := by intro x; simp [normalizedBumpTest_apply]
  nonneg_g := by intro x; simpa [normalizedBumpTest_apply] using calibrationG.nonneg_normed (μ:=volume) x
  nonneg_gp := by intro x; simpa [normalizedBumpTest_apply] using calibrationGP.nonneg_normed (μ:=volume) x
  mass_g := normalizedBumpTest_integral calibrationG
  mass_gp := normalizedBumpTest_integral calibrationGP
  gap := 8
  radius := 12
  gap_pos := by norm_num
  radius_pos := by norm_num
  bounds := by
    intro x hx y hy
    rw [normalizedBumpTest_support] at hx hy
    exact calibration_pair_geometry hx hy

/-- The literal five base profiles, with the three plateau
inclusions proved from fixed bump radii. -/
def standardProfiles : ActualCalibrationProfiles where
  g := normalizedBumpTest calibrationG
  gp := normalizedBumpTest calibrationGP
  f := plateauBumpTest calibrationF
  f1 := plateauBumpTest calibrationF1
  f2 := plateauBumpTest calibrationF2
  compact := by
    refine ⟨standardFreePair.compact.1,standardFreePair.compact.2,?_,?_,?_⟩ <;>
      simp [HasCompactSupport,plateauBumpTest_support,isCompact_closedBall]
  inner := by
    refine ⟨ball calibrationCenter 2,isOpen_ball,?_,?_⟩
    · rw [normalizedBumpTest_support]
      exact closedBall_subset_ball (by norm_num [calibrationG])
    · exact fun x hx => plateauBumpTest_one calibrationF2 hx
  middle := by
    refine ⟨ball calibrationCenter 4,isOpen_ball,?_,?_⟩
    · rw [plateauBumpTest_support]
      exact closedBall_subset_ball (by norm_num [calibrationF2])
    · exact fun x hx => plateauBumpTest_one calibrationF hx
  outer := by
    refine ⟨ball calibrationCenter 6,isOpen_ball,?_,?_⟩
    · rw [plateauBumpTest_support]
      exact closedBall_subset_ball (by norm_num [calibrationF])
    · exact fun x hx => plateauBumpTest_one calibrationF1 hx

theorem ordinary_profile_apply (μ : Fin 4) (g : Test) (x : E4) :
    profile [μ] g x = fderiv ℝ (g : E4 → ℂ) x (EuclideanSpace.single (μ+1) 1) := by
  simp [profile,LineDeriv.lineDerivOpCLM_apply,SchwartzMap.lineDerivOp_apply_eq_fderiv]

theorem ordinary_profile_support (μ : Fin 4) (g : Test) :
    tsupport (profile [μ] g) ⊆ tsupport g := by
  have h : (profile [μ] g : E4 → ℂ) =
      fun x => fderiv ℝ (g : E4 → ℂ) x (EuclideanSpace.single (μ+1) 1) := funext (ordinary_profile_apply μ g)
  rw [h]
  exact tsupport_fderiv_apply_subset ℝ _

def radialBand (r R : ℝ) : Set E4 :=
  closedBall calibrationCenter R ∩ (ball calibrationCenter r)ᶜ

def standardZone : CalibrationProfile → Set E4
  | .g | .dg _ => closedBall calibrationCenter 1
  | .gp => closedBall 0 1
  | .df2 _ => radialBand 2 3
  | .df _ => radialBand 4 5
  | .df1 _ => radialBand 6 7

theorem standard_zone_support (p : CalibrationProfile) :
    tsupport (standardProfiles.read 1 p) ⊆ standardZone p := by
  cases p with
  | g => simp [standardProfiles,ActualCalibrationProfiles.read,standardZone,normalizedBumpTest_support,calibrationG]
  | gp => simp [standardProfiles,ActualCalibrationProfiles.read,standardZone,normalizedBumpTest_support,calibrationGP]
  | dg μ =>
    simp only [standardProfiles,ActualCalibrationProfiles.read,Complex.ofReal_one,one_smul,standardZone]
    exact (ordinary_profile_support μ _).trans (by rw [normalizedBumpTest_support]; simp [calibrationG])
  | df μ =>
    simp only [standardProfiles,ActualCalibrationProfiles.read,Complex.ofReal_one,one_smul,standardZone]
    have h : (profile [μ] (plateauBumpTest calibrationF) : E4 → ℂ) = _ :=
      funext (ordinary_profile_apply μ _)
    rw [h]
    exact plateauDerivative_support calibrationF _
  | df1 μ =>
    simp only [standardProfiles,ActualCalibrationProfiles.read,Complex.ofReal_one,one_smul,standardZone]
    have h : (profile [μ] (plateauBumpTest calibrationF1) : E4 → ℂ) = _ :=
      funext (ordinary_profile_apply μ _)
    rw [h]
    exact plateauDerivative_support calibrationF1 _
  | df2 μ =>
    simp only [standardProfiles,ActualCalibrationProfiles.read,Complex.ofReal_one,one_smul,standardZone]
    have h : (profile [μ] (plateauBumpTest calibrationF2) : E4 → ℂ) = _ :=
      funext (ordinary_profile_apply μ _)
    rw [h]
    exact plateauDerivative_support calibrationF2 _

theorem standardZone_compact (p : CalibrationProfile) : IsCompact (standardZone p) := by
  cases p <;> simp only [standardZone,radialBand] <;>
    first | exact isCompact_closedBall _ _ |
      exact (isCompact_closedBall _ _).inter_right isOpen_ball.isClosed_compl

theorem standard_read_compact (p : CalibrationProfile) :
    HasCompactSupport (standardProfiles.read 1 p) :=
  (standardZone_compact p).of_isClosed_subset (isClosed_tsupport _) (standard_zone_support p)

theorem center_gp_disjoint :
    Disjoint (closedBall calibrationCenter 7) (closedBall (0:E4) 1) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have h := dist_triangle calibrationCenter x (0:E4)
  have h0 : dist calibrationCenter (0:E4) = 10 := by
    rw [dist_zero_right,calibrationCenter_norm]
  rw [h0,dist_comm calibrationCenter x] at h
  exact (by linarith [Metric.mem_closedBall.mp hx,Metric.mem_closedBall.mp hy] : False)

theorem band_disjoint_inner {r R s : ℝ} (h : s < r) :
    Disjoint (radialBand r R) (closedBall calibrationCenter s) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact hx.2 (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hy).trans_lt h))

theorem band_disjoint_band {r R s S : ℝ} (h : S < r) :
    Disjoint (radialBand r R) (radialBand s S) :=
  (band_disjoint_inner h).mono_right inter_subset_left

theorem standardZone_to_center (p : CalibrationProfile)
    (h : match p with | .gp => False | _ => True) :
    standardZone p ⊆ closedBall calibrationCenter 7 := by
  cases p <;> simp only [standardZone,radialBand] at * <;>
    first | contradiction | exact closedBall_subset_closedBall (by norm_num) |
      exact inter_subset_left.trans (closedBall_subset_closedBall (by norm_num))

theorem standard_read_gp_disjoint (p : CalibrationProfile)
    (h : match p with | .gp => False | _ => True) :
    Disjoint (tsupport (standardProfiles.read 1 p)) (tsupport (standardProfiles.read 1 .gp)) :=
  center_gp_disjoint.mono ((standard_zone_support p).trans (standardZone_to_center p h))
    (standard_zone_support .gp)

theorem standard_read_shell_inner (μ : Fin 4) (outer : Bool) :
    Disjoint (tsupport (standardProfiles.read 1 (if outer then .df1 μ else .df2 μ)))
      (tsupport (standardProfiles.read 1 .g)) := by
  cases outer
  · exact (band_disjoint_inner (s:=1) (r:=2) (R:=3) (by norm_num)).mono
      (standard_zone_support (.df2 μ)) (standard_zone_support .g)
  · exact (band_disjoint_inner (s:=1) (r:=6) (R:=7) (by norm_num)).mono
      (standard_zone_support (.df1 μ)) (standard_zone_support .g)

theorem standard_read_f_g (μ : Fin 4) :
    Disjoint (tsupport (standardProfiles.read 1 (.df μ)))
      (tsupport (standardProfiles.read 1 .g)) :=
  (band_disjoint_inner (s:=1) (r:=4) (R:=5) (by norm_num)).mono
    (standard_zone_support (.df μ)) (standard_zone_support .g)

theorem standard_read_shell_f (ν μ : Fin 4) (second : Bool) :
    Disjoint (tsupport (standardProfiles.read 1 (if second then .df2 ν else .df1 ν)))
      (tsupport (standardProfiles.read 1 (.df μ))) := by
  cases second
  · exact (band_disjoint_band (r:=6) (R:=7) (s:=4) (S:=5) (by norm_num)).mono
      (standard_zone_support (.df1 ν)) (standard_zone_support (.df μ))
  · exact ((band_disjoint_band (r:=4) (R:=5) (s:=2) (S:=3) (by norm_num)).symm).mono
      (standard_zone_support (.df2 ν)) (standard_zone_support (.df μ))

theorem standard_nested_separated (k l : CurrentKind) (ν μ : Fin 4) (second : Bool) :
    (nestedWord k l ν μ second).Pairwise (fun s t =>
      Disjoint (tsupport (standardProfiles.read 1 s.profile))
        (tsupport (standardProfiles.read 1 t.profile))) := by
  have hf := standard_read_shell_f ν μ second
  have hg := standard_read_shell_inner ν (!second)
  cases second <;> simp only [Bool.false_eq_true,if_false,if_true,Bool.not_false,Bool.not_true] at hf hg <;>
    simp [nestedWord,hf,hg,List.pairwise_cons,standard_read_f_g,standard_read_gp_disjoint]

/-- The actual unit-scale base profiles and real nonnegative pair
give all compact disjoint template words, with no assumptions. -/
def standardFreeCalibration : ActualFreeCalibration where
  base := standardProfiles
  pair := standardFreePair
  pair_g := rfl
  pair_gp := rfl
  compact := standard_read_compact
  separated := by
    intro r j
    cases r
    · simp [readTemplate,divTemplate,divergenceWord,standard_read_gp_disjoint]
    · simp [readTemplate,divTemplate,divergenceWord,standard_read_gp_disjoint]
    · simp [readTemplate,zTemplate,zWord,standard_read_gp_disjoint]
    · exact standard_nested_separated .S .S _ _ _
    · exact standard_nested_separated .S .T _ _ _
    · exact standard_nested_separated .T .S _ _ _
    · exact standard_nested_separated .T .T _ _ _


/-- Pullback by the exact physical dilation x↦a⁻¹x. -/
def scaleEquiv (a : ℝ) (ha : 0 < a) : E4 ≃L[ℝ] E4 where
  toLinearEquiv := {
    toFun := fun x => a⁻¹ • x
    invFun := fun x => a • x
    map_add' := fun x y => smul_add _ _ _
    map_smul' := by intro r x; simp [smul_smul,mul_comm]
    left_inv := by intro x; dsimp only; rw [smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
    right_inv := by intro x; dsimp only; rw [smul_smul,inv_mul_cancel₀ ha.ne',one_smul] }
  continuous_toFun := continuous_const_smul a⁻¹
  continuous_invFun := continuous_const_smul a

def scaleTest (a : ℝ) (ha : 0 < a) (f : Test) : Test :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleEquiv a ha) f

theorem scaleTest_apply (a : ℝ) (ha : 0 < a) (f : Test) (x : E4) :
    scaleTest a ha f x = f (a⁻¹ • x) := by
  simp [scaleTest,scaleEquiv]

theorem scaleTest_support (a : ℝ) (ha : 0 < a) (f : Test) :
    tsupport (scaleTest a ha f) = (scaleEquiv a ha) ⁻¹' tsupport f :=
  tsupport_comp_eq_preimage f (scaleEquiv a ha).toHomeomorph

theorem scaleTest_compact (a : ℝ) (ha : 0 < a) (f : Test) (h : HasCompactSupport f) :
    HasCompactSupport (scaleTest a ha f) := by
  change IsCompact (tsupport (scaleTest a ha f))
  rw [scaleTest_support]
  exact (scaleEquiv a ha).toHomeomorph.isCompact_preimage.2 h

theorem scaleTest_plateau (a : ℝ) (ha : 0 < a) (g f : Test)
    (h : ∃ U : Set E4, IsOpen U ∧ tsupport g ⊆ U ∧ ∀ x ∈ U, f x=1) :
    ∃ U : Set E4, IsOpen U ∧ tsupport (scaleTest a ha g) ⊆ U ∧
      ∀ x ∈ U, scaleTest a ha f x=1 := by
  obtain ⟨U,hU,hsub,hf⟩ := h
  refine ⟨(scaleEquiv a ha) ⁻¹' U,hU.preimage (scaleEquiv a ha).continuous,?_,?_⟩
  · rw [scaleTest_support]; exact preimage_mono hsub
  · intro x hx; exact hf _ hx

def scaledProfiles (base : ActualCalibrationProfiles) (a : ℝ) (ha : 0 < a) :
    ActualCalibrationProfiles where
  g := scaleTest a ha base.g
  gp := scaleTest a ha base.gp
  f := scaleTest a ha base.f
  f1 := scaleTest a ha base.f1
  f2 := scaleTest a ha base.f2
  compact := ⟨scaleTest_compact a ha _ base.compact.1,
    scaleTest_compact a ha _ base.compact.2.1,
    scaleTest_compact a ha _ base.compact.2.2.1,
    scaleTest_compact a ha _ base.compact.2.2.2.1,
    scaleTest_compact a ha _ base.compact.2.2.2.2⟩
  inner := scaleTest_plateau a ha _ _ base.inner
  middle := scaleTest_plateau a ha _ _ base.middle
  outer := scaleTest_plateau a ha _ _ base.outer

theorem scaledProfiles_scaledFrom (base : ActualCalibrationProfiles) (a : ℝ) (ha : 0 < a) :
    (scaledProfiles base a ha).scaledFrom base a := by
  intro x
  exact ⟨scaleTest_apply a ha _ x,scaleTest_apply a ha _ x,scaleTest_apply a ha _ x,
    scaleTest_apply a ha _ x,scaleTest_apply a ha _ x⟩

theorem scaledOrdinaryProfile (a : ℝ) (ha : 0 < a) (f : Test) (μ : Fin 4) :
    (a:ℂ) • profile [μ] (scaleTest a ha f) = scaleTest a ha (profile [μ] f) := by
  ext x
  rw [scaleTest_apply]
  exact stripped_derivative_dilation a ha f (scaleTest a ha f)
    (scaleTest_apply a ha f) μ x

/-- All derivatives in the actual template are stripped correctly:
a times physical derivative, equivalently the pullback of the
ordinary base derivative. No extra mesh Jacobian on a profile. -/
theorem scaledProfiles_read (base : ActualCalibrationProfiles) (a : ℝ) (ha : 0 < a)
    (p : CalibrationProfile) :
    (scaledProfiles base a ha).read a p = scaleTest a ha (base.read 1 p) := by
  have hreal (f : Test) (μ : Fin 4) :
      a • profile [μ] (scaleTest a ha f) = scaleTest a ha (profile [μ] f) := by
    ext x
    have h := congrFun (congrArg DFunLike.coe (scaledOrdinaryProfile a ha f μ)) x
    simpa [Complex.real_smul] using h
  cases p <;> simp [scaledProfiles,ActualCalibrationProfiles.read,hreal]

theorem scaledFreeCalibration_separated (base : ActualFreeCalibration)
    (a : ℝ) (ha : 0 < a) (r : ReadKind) (j : Fin (readTemplate r).n) :
    ((readTemplate r).word j).Pairwise (fun s t =>
      Disjoint (tsupport ((scaledProfiles base.base a ha).read a s.profile))
        (tsupport ((scaledProfiles base.base a ha).read a t.profile))) := by
  apply (base.separated r j).imp
  intro s t h
  simp only [scaledProfiles_read,scaleTest_support]
  exact h.preimage _


end
end ChargeCalibration

