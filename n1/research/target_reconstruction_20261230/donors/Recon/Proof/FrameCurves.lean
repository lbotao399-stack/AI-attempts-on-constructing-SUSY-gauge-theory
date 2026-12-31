import Recon.Proof.FrameStrip
import Recon.Proof.RankOneTrack

/-! # The curves for the two frames and their relations

`rC`: rotations of space about the second axis; `bC k`: rotations in the plane `(x₀, x_k)`; `tC v`: translations along `v`; `sC v`: rotations in the
plane `(x₀, x₃)` about the point `v`. -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology

open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

namespace Recon

namespace Fr

open Poin Rig Near

/-! ## The matrices -/

theorem half_der (t : ℝ) : HasDerivAt (fun t : ℝ => (Real.cos (t / 2) : ℂ)) (-(Real.sin (t / 2) : ℂ) / 2) t ∧
    HasDerivAt (fun t : ℝ => (Real.sin (t / 2) : ℂ)) ((Real.cos (t / 2) : ℂ) / 2) t := by
  have h := (hasDerivAt_id t).div_const 2
  constructor
  · convert! (h.cos).ofReal_comp using 1; simp; ring
  · convert! (h.sin).ofReal_comp using 1; simp; ring

theorem half_smooth : (ContDiff ℝ ∞ fun t : ℝ => (Real.cos (t / 2) : ℂ)) ∧ ContDiff ℝ ∞ fun t : ℝ => (Real.sin (t / 2) : ℂ) :=
  ⟨Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp (contDiff_id.div_const 2)),
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp (contDiff_id.div_const 2))⟩

theorem rr_val (t : ℝ) : (rr t).1 = !![(Real.cos (t / 2) : ℂ), -(Real.sin (t / 2) : ℂ); (Real.sin (t / 2) : ℂ), (Real.cos (t / 2) : ℂ)] := rfl

theorem cj_rr (t : ℝ) : cj (rr t) = rr t := by
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  change (starRingEnd ℂ) ((rr t).1 i j) = _
  rw [rr_val]
  fin_cases i <;> fin_cases j <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin, Complex.conj_ofReal]

theorem b2_val (t : ℝ) : boost 2 (t * I) =
    !![(Real.cos (t / 2) : ℂ) + I * Real.sin (t / 2), 0; 0, (Real.cos (t / 2) : ℂ) - I * Real.sin (t / 2)] := by
  rw [Plane.boost_half, Plane.half]; ext i j; fin_cases i <;> fin_cases j <;> simp

theorem b0_val (t : ℝ) : boost 0 (t * I) = !![(Real.cos (t / 2) : ℂ), I * Real.sin (t / 2); I * Real.sin (t / 2), (Real.cos (t / 2) : ℂ)] := by
  rw [Plane.boost_half, Plane.half]; ext i j; fin_cases i <;> fin_cases j <;> simp

theorem Ct_val (t : ℝ) : (Ct t).1 = !![(Real.cos (t / 2) : ℂ) + I * Real.sin (t / 2), 0; 0, (Real.cos (t / 2) : ℂ) - I * Real.sin (t / 2)] ∧
    (Ct' t).1 = !![(Real.cos (t / 2) : ℂ) + I * Real.sin (t / 2), 0; 0, (Real.cos (t / 2) : ℂ) - I * Real.sin (t / 2)] := by
  refine ⟨b2_val t, ?_⟩
  change (boost 2 (t * I))ᵀ = _
  rw [b2_val]; ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The derivatives of the three rotations at the identity. -/
def dR : M2 := !![0, -(1 / 2); 1 / 2, 0]

def d3 : M2 := !![I / 2, 0; 0, -(I / 2)]

def d1 : M2 := !![0, I / 2; I / 2, 0]

/-! ## The curves -/

/-- The rotation about the second axis. -/
def gR (t : ℝ) : Mo := ⟨rr t, cj (rr t), 0, rr_unitary t, mem_cj (rr_unitary t)⟩

theorem rr_curve : (∀ i j, ContDiff ℝ ∞ fun t => (rr t).1 i j) ∧ ∀ i j, HasDerivAt (fun t => (rr t).1 i j) (dR i j) 0 := by
  obtain ⟨c, s⟩ := half_der 0
  obtain ⟨c', s'⟩ := half_smooth
  simp only [zero_div, Real.cos_zero, Real.sin_zero, Complex.ofReal_zero, Complex.ofReal_one, neg_zero] at c s
  refine ⟨fun i j => ?_, fun i j => ?_⟩ <;> simp only [rr_val] <;> fin_cases i <;> fin_cases j
  · exact c'
  · exact s'.neg
  · exact s'
  · exact c'
  · exact c
  · exact s.neg
  · exact s
  · exact c

def rC : Crv where
  m := gR
  a := dR
  b := dR
  w := 0
  sA := rr_curve.1
  sB := by simp only [gR, cj_rr]; exact rr_curve.1
  sy := contDiff_const
  dA := rr_curve.2
  dB := by simp only [gR, cj_rr]; exact rr_curve.2
  dy := hasDerivAt_const _ _
  z := ⟨Rank.rr_zero, (cj_rr 0).trans Rank.rr_zero, rfl⟩

theorem b2_curve : (∀ i j, ContDiff ℝ ∞ fun t : ℝ => boost 2 (t * I) i j) ∧ ∀ i j, HasDerivAt (fun t : ℝ => boost 2 (t * I) i j) (d3 i j) 0 := by
  obtain ⟨c, s⟩ := half_der 0
  obtain ⟨c', s'⟩ := half_smooth
  simp only [zero_div, Real.cos_zero, Real.sin_zero, Complex.ofReal_zero, Complex.ofReal_one, neg_zero] at c s
  refine ⟨fun i j => ?_, fun i j => ?_⟩ <;> simp only [b2_val] <;> fin_cases i <;> fin_cases j
  · exact c'.add (contDiff_const.mul s')
  · exact contDiff_const
  · exact contDiff_const
  · exact c'.sub (contDiff_const.mul s')
  · convert! c.add (s.const_mul I) using 1; simp [d3]; ring
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · convert! c.sub (s.const_mul I) using 1; simp [d3]; ring

theorem b0_curve : (∀ i j, ContDiff ℝ ∞ fun t : ℝ => boost 0 (t * I) i j) ∧ ∀ i j, HasDerivAt (fun t : ℝ => boost 0 (t * I) i j) (d1 i j) 0 := by
  obtain ⟨c, s⟩ := half_der 0
  obtain ⟨c', s'⟩ := half_smooth
  simp only [zero_div, Real.cos_zero, Real.sin_zero, Complex.ofReal_zero, Complex.ofReal_one, neg_zero] at c s
  have k : HasDerivAt (fun t : ℝ => I * (Real.sin (t / 2) : ℂ)) (I / 2) 0 := by convert! s.const_mul I using 1; ring
  refine ⟨fun i j => ?_, fun i j => ?_⟩ <;> simp only [b0_val] <;> fin_cases i <;> fin_cases j
  · exact c'
  · exact contDiff_const.mul s'
  · exact contDiff_const.mul s'
  · exact c'
  · exact c
  · exact k
  · exact k
  · exact c

theorem d3_symm (i j : Fin 2) : d3 j i = d3 i j := by fin_cases i <;> fin_cases j <;> rfl

theorem d1_symm (i j : Fin 2) : d1 j i = d1 i j := by fin_cases i <;> fin_cases j <;> rfl

/-- The rotation in the plane `(x₀, x₃)`. -/
def bC : Crv where
  m := gB
  a := d3
  b := d3
  w := 0
  sA := b2_curve.1
  sB i j := b2_curve.1 j i
  sy := contDiff_const
  dA := b2_curve.2
  dB i j := d3_symm i j ▸ b2_curve.2 j i
  dy := hasDerivAt_const _ _
  z := ⟨Ct_zero.1, Ct_zero.2, rfl⟩

theorem b0_mem (t : ℝ) : (boost 0 (t * I))ᵀ ∈ unitaryGroup (Fin 2) ℂ := by
  refine Matrix.mem_unitaryGroup_iff'.mpr ?_
  have := congrArg Matrix.transpose (Matrix.mem_unitaryGroup_iff.mp (boost_unitary 0 t))
  rwa [Matrix.transpose_mul, Matrix.transpose_one] at this

theorem b0_zero : boost 0 ((0 : ℝ) * I) = 1 := by
  rw [b0_val]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The rotation in the plane `(x₀, x₁)`. -/
def eC : Crv where
  m t := ⟨⟨boost 0 (t * I), boost_det 0 _⟩, ⟨(boost 0 (t * I))ᵀ, by rw [Matrix.det_transpose, boost_det]⟩, 0, boost_unitary 0 t, b0_mem t⟩
  a := d1
  b := d1
  w := 0
  sA := b0_curve.1
  sB i j := b0_curve.1 j i
  sy := contDiff_const
  dA := b0_curve.2
  dB i j := d1_symm i j ▸ b0_curve.2 j i
  dy := hasDerivAt_const _ _
  z := ⟨Subtype.ext b0_zero, Subtype.ext ((congrArg Matrix.transpose b0_zero).trans Matrix.transpose_one), rfl⟩

/-- The translation along `v`. -/
def tC (v : E4) : Crv where
  m t := gT (t • v)
  a := 0
  b := 0
  w := v
  sA _ _ := contDiff_const
  sB _ _ := contDiff_const
  sy := contDiff_id.smul contDiff_const
  dA _ _ := hasDerivAt_const _ _
  dB _ _ := hasDerivAt_const _ _
  dy := by
    have := (hasDerivAt_id (0 : ℝ)).smul_const v
    rwa [one_smul] at this
  z := ⟨rfl, rfl, zero_smul _ _⟩

/-! ## The Lie algebra of the rotations -/

variable {c d : ℂ}

theorem rel_r3 (h : c ^ 2 + d ^ 2 = 1) : d3 * !![c, -d; d, c] =
    (c ^ 2 - d ^ 2) • (!![c, -d; d, c] * d3) + (-(2 * d * c)) • (!![c, -d; d, c] * d1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [d3, d1, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (-(I / 2 * c)) * h
  · linear_combination (I / 2 * d) * h
  · linear_combination (I / 2 * d) * h
  · linear_combination (I / 2 * c) * h

theorem rel_r1 (h : c ^ 2 + d ^ 2 = 1) : d1 * !![c, -d; d, c] = (c ^ 2 - d ^ 2) • (!![c, -d; d, c] * d1) + (2 * d * c) • (!![c, -d; d, c] * d3) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [d3, d1, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (-(I / 2 * d)) * h
  · linear_combination (-(I / 2 * c)) * h
  · linear_combination (-(I / 2 * c)) * h
  · linear_combination (I / 2 * d) * h

theorem rel_br (h : c ^ 2 + d ^ 2 = 1) : dR * !![c + I * d, 0; 0, c - I * d] =
    (c ^ 2 - d ^ 2) • (!![c + I * d, 0; 0, c - I * d] * dR) + (2 * d * c) • (!![c + I * d, 0; 0, c - I * d] * d1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dR, d1, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (1 / 2 * (c - I * d)) * h - c * d ^ 2 * I_sq
  · linear_combination (-(1 / 2 * (c + I * d))) * h + c * d ^ 2 * I_sq

theorem rel_b1 (h : c ^ 2 + d ^ 2 = 1) : d1 * !![c + I * d, 0; 0, c - I * d] =
    (c ^ 2 - d ^ 2) • (!![c + I * d, 0; 0, c - I * d] * d1) + (-(2 * d * c)) • (!![c + I * d, 0; 0, c - I * d] * dR) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dR, d1, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (-(1 / 2 * (I * c - I ^ 2 * d))) * h - c ^ 2 * d * I_sq
  · linear_combination (-(1 / 2 * (I * c + I ^ 2 * d))) * h + c ^ 2 * d * I_sq

/-- The half angle. -/
theorem half_angle (t : ℝ) : (Real.cos (t / 2) : ℂ) ^ 2 + (Real.sin (t / 2) : ℂ) ^ 2 = 1 ∧
    (Real.cos t : ℂ) = (Real.cos (t / 2) : ℂ) ^ 2 - (Real.sin (t / 2) : ℂ) ^ 2 ∧
      (Real.sin t : ℂ) = 2 * (Real.sin (t / 2) : ℂ) * (Real.cos (t / 2) : ℂ) :=
  ⟨by exact_mod_cast Real.cos_sq_add_sin_sq (t / 2), by exact_mod_cast (Plane.double t).1, by exact_mod_cast (Plane.double t).2⟩

end Fr

end Recon
