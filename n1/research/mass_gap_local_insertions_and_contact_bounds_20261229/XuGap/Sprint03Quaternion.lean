import XuGap.Sprint03RawScore
import Mathlib.Analysis.Quaternion
import Mathlib.Algebra.Star.Unitary
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Concrete private-plaquette rotations. Work in the unit quaternion
realization of SU(2), in color axes chosen after fixing the exterior. -/
noncomputable section
open MeasureTheory
open scoped Quaternion
namespace XuGap.Sprint03.Link

abbrev S3 := unitary ℍ

theorem mem_sphere (q : ℍ) : q ∈ unitary ℍ ↔ Quaternion.normSq q = 1 := by
  constructor
  · intro h
    rw [Quaternion.normSq_def, h.2]
    rfl
  intro h
  rw [unitary.mem_iff, Quaternion.star_mul_self, Quaternion.self_mul_star, h]
  exact ⟨rfl, rfl⟩

theorem compactS3 : CompactSpace S3 := by
  haveI := FiniteDimensional.proper ℝ ℍ
  apply isCompact_iff_compactSpace.mp
  have h : (unitary ℍ : Set ℍ) = Metric.sphere (0 : ℍ) 1 := by
    ext q
    change q ∈ unitary ℍ ↔ _
    rw [mem_sphere, Quaternion.normSq_eq_norm_mul_self, Metric.mem_sphere, dist_zero_right]
    constructor
    · intro hq
      nlinarith [norm_nonneg q]
    · intro hq
      rw [hq, one_mul]
  rw [h]
  exact isCompact_sphere _ _

def w (q : S3) := q.val.re
def u (q : S3) := q.val.imI
def v (q : S3) := q.val.imJ

theorem unit_coords (q : S3) : |w q| ≤ 1 ∧ |u q| ≤ 1 ∧ |v q| ≤ 1 := by
  have h := (mem_sphere _).mp q.property
  rw [Quaternion.normSq_def'] at h
  unfold w u v
  refine ⟨?_, ?_, ?_⟩ <;> apply abs_le.mpr <;> constructor <;>
    nlinarith [sq_nonneg q.val.re, sq_nonneg q.val.imI, sq_nonneg q.val.imJ,
      sq_nonneg q.val.imK]

def qi (t : ℝ) : S3 :=
  ⟨⟨Real.cos (t/2), Real.sin (t/2), 0, 0⟩, (mem_sphere _).mpr (by
    rw [Quaternion.normSq_def']
    dsimp
    nlinarith [Real.sin_sq_add_cos_sq (t/2)])⟩

def qj (t : ℝ) : S3 :=
  ⟨⟨Real.cos (t/2), 0, Real.sin (t/2), 0⟩, (mem_sphere _).mpr (by
    rw [Quaternion.normSq_def']
    dsimp
    nlinarith [Real.sin_sq_add_cos_sq (t/2)])⟩

theorem qi_zero : qi 0 = 1 := by
  apply Subtype.ext
  simp [qi]
  rfl

theorem qj_zero : qj 0 = 1 := by
  apply Subtype.ext
  simp [qj]
  rfl

theorem rotate_i (t : ℝ) (q : S3) :
    w (qi t * q * qi t) = w q * Real.cos t - u q * Real.sin t ∧
    u (qi t * q * qi t) = u q * Real.cos t + w q * Real.sin t ∧
    v (qi t * q * qi t) = v q := by
  have c : Real.cos t = Real.cos (t/2) * Real.cos (t/2) - Real.sin (t/2) * Real.sin (t/2) :=
    by simpa only [show t/2 + t/2 = t by ring] using Real.cos_add (t/2) (t/2)
  have s : Real.sin t = Real.sin (t/2) * Real.cos (t/2) + Real.cos (t/2) * Real.sin (t/2) :=
    by simpa only [show t/2 + t/2 = t by ring] using Real.sin_add (t/2) (t/2)
  rw [c, s]
  simp only [w, u, v, qi, Submonoid.coe_mul, Quaternion.mul_re, Quaternion.mul_imI,
    Quaternion.mul_imJ, Quaternion.mul_imK]
  refine ⟨by ring, by ring, ?_⟩
  linarith only [congrArg (fun z => q.val.imJ * z) (Real.sin_sq_add_cos_sq (t/2))]

theorem rotate_j (t : ℝ) (q : S3) :
    w (qj t * q * qj t) = w q * Real.cos t - v q * Real.sin t ∧
    v (qj t * q * qj t) = v q * Real.cos t + w q * Real.sin t ∧
    u (qj t * q * qj t) = u q := by
  have c : Real.cos t = Real.cos (t/2) * Real.cos (t/2) - Real.sin (t/2) * Real.sin (t/2) :=
    by simpa only [show t/2 + t/2 = t by ring] using Real.cos_add (t/2) (t/2)
  have s : Real.sin t = Real.sin (t/2) * Real.cos (t/2) + Real.cos (t/2) * Real.sin (t/2) :=
    by simpa only [show t/2 + t/2 = t by ring] using Real.sin_add (t/2) (t/2)
  rw [c, s]
  simp only [w, u, v, qj, Submonoid.coe_mul, Quaternion.mul_re, Quaternion.mul_imI,
    Quaternion.mul_imJ, Quaternion.mul_imK]
  refine ⟨by ring, by ring, ?_⟩
  linarith only [congrArg (fun z => q.val.imI * z) (Real.sin_sq_add_cos_sq (t/2))]

variable [MeasurableSpace S3] [BorelSpace S3]
  (μ : Measure S3) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]

def sandwich (γ : ℝ → S3) (hγ : γ 0 = 1) : Motion μ where
  act t x := γ t * x * γ t
  start x := by rw [hγ, one_mul, mul_one]
  cont _ := (continuous_const.mul continuous_id).mul continuous_const
  pres t := (measurePreserving_mul_right μ (γ t)).comp (measurePreserving_mul_left μ (γ t))

def X := sandwich μ qi qi_zero
def Y := sandwich μ qj qj_zero

omit [BorelSpace S3] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] in
theorem plane {Z : Motion μ} {f : S3 → ℝ} (hf : Continuous f)
    (h : ∀ t q, w (Z.act t q) = w q * Real.cos t - f q * Real.sin t ∧
      f (Z.act t q) = f q * Real.cos t + w q * Real.sin t) :
    Along Z f w ∧ Along Z w (fun q => -f q) := by
  have hw : Continuous w := Quaternion.continuous_re.comp continuous_subtype_val
  refine ⟨⟨hf, hw, ?_⟩, ⟨hw, hf.neg, ?_⟩⟩
  · intro q t
    simp_rw [fun r => (h r q).2, (h t q).1]
    convert ((Real.hasDerivAt_cos t).const_mul (f q)).add
      ((Real.hasDerivAt_sin t).const_mul (w q)) using 1
    ring
  · intro q t
    simp_rw [fun r => (h r q).1, (h t q).2]
    convert ((Real.hasDerivAt_cos t).const_mul (w q)).sub
      ((Real.hasDerivAt_sin t).const_mul (f q)) using 1
    ring

theorem plane_i : Along (X μ) u w ∧ Along (X μ) w (fun q => -u q) :=
  plane μ (Quaternion.continuous_imI.comp continuous_subtype_val)
    (fun t q => ⟨(rotate_i t q).1, (rotate_i t q).2.1⟩)

theorem plane_j : Along (Y μ) v w ∧ Along (Y μ) w (fun q => -v q) :=
  plane μ (Quaternion.continuous_imJ.comp continuous_subtype_val)
    (fun t q => ⟨(rotate_j t q).1, (rotate_j t q).2.1⟩)

end XuGap.Sprint03.Link
#print axioms XuGap.Sprint03.Link.S3
#print axioms XuGap.Sprint03.Link.mem_sphere
#print axioms XuGap.Sprint03.Link.compactS3
#print axioms XuGap.Sprint03.Link.w
#print axioms XuGap.Sprint03.Link.u
#print axioms XuGap.Sprint03.Link.v
#print axioms XuGap.Sprint03.Link.unit_coords
#print axioms XuGap.Sprint03.Link.qi
#print axioms XuGap.Sprint03.Link.qj
#print axioms XuGap.Sprint03.Link.qi_zero
#print axioms XuGap.Sprint03.Link.qj_zero
#print axioms XuGap.Sprint03.Link.rotate_i
#print axioms XuGap.Sprint03.Link.rotate_j
#print axioms XuGap.Sprint03.Link.sandwich
#print axioms XuGap.Sprint03.Link.X
#print axioms XuGap.Sprint03.Link.Y
#print axioms XuGap.Sprint03.Link.plane
#print axioms XuGap.Sprint03.Link.plane_i
#print axioms XuGap.Sprint03.Link.plane_j
