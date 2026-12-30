import XuGap.ActualU1AdjointAlgebraU01
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! Original ward20 native T_a = -iσ_a/2 convention. The primary
Wilson derivative is the outgoing plus incoming signed plaquette
trace difference. This file verifies its exact affine curvature
face moment and coefficient 1; it does not formalize differentiating
a nonflat Wilson action or the analytic EOM row bound. -/
namespace XuGap.ActualGaugeForceAffineReading851
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open scoped BigOperators Matrix
noncomputable section

def T (a : Fin 3) : Mat2 := ((-1/2 : ℝ) : ℂ) • colorBasis a

def lieMat (b : Fin 3 → ℝ) : Mat2 := ∑ j, (b j : ℂ) • T j

theorem trace_T (a b : Fin 3) : traceReal (T a * T b) =
    if a = b then -(1/2 : ℝ) else 0 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [T,traceReal,colorBasis,Matrix.trace,Matrix.mul_apply,
      Fin.sum_univ_two,Complex.add_re,Complex.mul_re,Complex.mul_im]

theorem coeff_lieMat (b : Fin 3 → ℝ) (a : Fin 3) :
    colorCoeff (lieMat b) a = -(1/2 : ℝ) * b a := by
  unfold lieMat
  rw [colorCoeff_sum]
  simp only [T, colorCoeff_smul, colorCoeff_basis]
  rw [Finset.sum_eq_single a]
  · simp; ring
  · intro j _ h
    simp [Ne.symm h]
  · simp

theorem trace_lieMat (a : Fin 3) (b : Fin 3 → ℝ) :
    traceReal (T a * lieMat b) = -(1/2 : ℝ) * b a := by
  have h := coeff_lieMat b a
  unfold T traceReal colorCoeff at *
  rw [Matrix.smul_mul, Matrix.trace_smul]
  simp [Complex.mul_re] at *
  unfold traceReal at h
  nlinarith only [h]

abbrev Pos := Fin 4 → ℝ

def e (μ : Fin 4) : Pos := fun j => if j=μ then 1 else 0

def affine (c : Fin 3 → ℝ) (s : Fin 3 → Fin 4 → ℝ) (x : Pos) : Fin 3 → ℝ :=
  fun a=>c a+∑ j,s a j*x j

def squareMoment (c : Fin 3 → ℝ) (s : Fin 3 → Fin 4 → ℝ)
    (x : Pos) (μ ν : Fin 4) : Fin 3 → ℝ :=
  affine c s (fun j=>x j+(e μ j+e ν j)/2)

/-- Upper versus lower actual incident plaquette affine square averages. -/
theorem square_backward (c : Fin 3 → ℝ) (s : Fin 3 → Fin 4 → ℝ)
    (x : Pos) (μ ν : Fin 4) (a : Fin 3) :
    squareMoment c s x μ ν a -
      squareMoment c s (fun j=>x j-e μ j) μ ν a = s a μ := by
  unfold squareMoment affine
  have h : (∑ j:Fin 4, s a j*(x j+(e μ j+e ν j)/2)) -
      (∑ j:Fin 4, s a j*(x j-e μ j+(e μ j+e ν j)/2)) =
      ∑ j:Fin 4, s a j*e μ j := by
    rw [←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun _ _=>by ring)
  linarith [show (∑ j:Fin 4,s a j*e μ j)=s a μ by simp [e]]

/-- The sign of the inverse occurrence in the square based x and of
the positive occurrence in the square based x-e_mu is exactly this
trace difference. -/
def oneLink (c : Fin 3 → ℝ) (s : Fin 3 → Fin 4 → ℝ)
    (x : Pos) (μ ν : Fin 4) (a : Fin 3) : ℝ :=
  traceReal (T a * lieMat (squareMoment c s (fun j=>x j-e μ j) μ ν)) -
    traceReal (T a * lieMat (squareMoment c s x μ ν))

theorem oneLink_read (c : Fin 3 → ℝ) (s : Fin 3 → Fin 4 → ℝ)
    (x : Pos) (μ ν : Fin 4) (a : Fin 3) :
    oneLink c s x μ ν a = s a μ / 2 := by
  unfold oneLink
  rw [trace_lieMat,trace_lieMat]
  linarith [square_backward c s x μ ν a]

/-- Same native force averages the outgoing and transported incoming
link contributions. Transport is identity at the linearized flat
read since the force vanishes at identity. -/
def twoLink (c : Fin 3 → ℝ) (s : Fin 3 → Fin 4 → ℝ)
    (x : Pos) (μ ν : Fin 4) (a : Fin 3) : ℝ :=
  oneLink c s x μ ν a + oneLink c s (fun j=>x j-e ν j) μ ν a

theorem twoLink_read (c : Fin 3 → ℝ) (s : Fin 3 → Fin 4 → ℝ)
    (x : Pos) (μ ν : Fin 4) (a : Fin 3) :
    twoLink c s x μ ν a = s a μ := by
  unfold twoLink
  rw [oneLink_read,oneLink_read]
  ring

def forceAffine (c : Fin 4 → Fin 4 → Fin 3 → ℝ)
    (s : Fin 4 → Fin 4 → Fin 3 → Fin 4 → ℝ) (x : Pos)
    (ν : Fin 4) (a : Fin 3) : ℝ :=
  ∑ μ : Fin 4, if μ=ν then 0 else twoLink (c μ ν) (s μ ν) x μ ν a

theorem forceAffine_read (c : Fin 4 → Fin 4 → Fin 3 → ℝ)
    (s : Fin 4 → Fin 4 → Fin 3 → Fin 4 → ℝ) (x : Pos)
    (ν : Fin 4) (a : Fin 3) :
    forceAffine c s x ν a = ∑ μ : Fin 4, if μ=ν then 0 else s μ ν a μ := by
  unfold forceAffine
  simp only [twoLink_read]

end
end XuGap.ActualGaugeForceAffineReading851
#print axioms XuGap.ActualGaugeForceAffineReading851.trace_T
#print axioms XuGap.ActualGaugeForceAffineReading851.trace_lieMat
#print axioms XuGap.ActualGaugeForceAffineReading851.square_backward
#print axioms XuGap.ActualGaugeForceAffineReading851.twoLink_read
#print axioms XuGap.ActualGaugeForceAffineReading851.forceAffine_read
