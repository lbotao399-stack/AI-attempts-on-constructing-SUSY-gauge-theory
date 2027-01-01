import ExactContacts.LinkChord

/-!
# Clipping the real chord only outside its positive normalization chart
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualU1AdjointAlgebraU01
variable {u v : SU2} {t : ℝ}

def rootScale (u : SU2) (t : ℝ) := Real.sqrt (scale u t)

def scaled (u : SU2) (t : ℝ) : Mat2 := (rootScale u t : ℂ)⁻¹ • chord u t

theorem cancel_root (h : 0 < scale u t) :
    (rootScale u t : ℂ)⁻¹ ^ 2 * (scale u t : ℂ) = 1 := by
  have s : rootScale u t ^ 2 = scale u t := Real.sq_sqrt h.le
  rw [inv_pow,←Complex.ofReal_pow,s,inv_mul_cancel₀ (by exact_mod_cast h.ne')]

theorem special (h : 0 < scale u t) :
    scaled u t ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  constructor
  · apply Matrix.mem_unitaryGroup_iff'.mpr
    rw [scaled,star_smul,star_inv₀,Complex.star_def,
      Complex.conj_ofReal,smul_mul_assoc,mul_smul_comm,chord_square,smul_smul,smul_smul,
      ←pow_two,cancel_root h,one_smul]
  change (scaled u t).det = 1
  rw [scaled,Matrix.det_smul,Fintype.card_fin,chord_det,cancel_root h]

def move (u : SU2) (t : ℝ) : SU2 :=
  if h : 0 < scale u t then ⟨⟨scaled u t,(special h).1⟩,(special h).2⟩ else 1

theorem move_matrix (h : 0 < scale u t) : fundamental (move u t) = scaled u t := by
  rw [move,dif_pos h]
  rfl

theorem reconstruct (h : 0 < scale u t) :
    (rootScale u t : ℂ) • fundamental (move u t) = chord u t := by
  have p : 0 < rootScale u t := Real.sqrt_pos.mpr h
  rw [move_matrix h,scaled,smul_smul,mul_inv_cancel₀ (by exact_mod_cast p.ne'),one_smul]

theorem move_zero (u : SU2) : move u 0 = 1 := by
  apply XuGap.ActualSU2HaarU01.mat_injective
  change fundamental (move u 0) = fundamental 1
  rw [move_matrix (by simp [scale]),fund_one]
  simp [scaled,rootScale,scale,chord]

end ExactContacts.Radial
