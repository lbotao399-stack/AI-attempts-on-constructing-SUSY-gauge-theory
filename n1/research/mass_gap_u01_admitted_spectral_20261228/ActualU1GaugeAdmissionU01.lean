import XuGap.ActualFiniteSU2OverlapU01
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
set_option linter.unnecessarySeqFocus false
namespace XuGap.ActualU1GaugeAdmissionU01
noncomputable section
open scoped Matrix BigOperators Matrix.L2OpNorm
open MeasureTheory Complex
open ActualFiniteSU2OverlapU01

theorem fund_unitaryL (u : SU2) : star (fundamental u)*fundamental u=1 := u.val.property.1
theorem fund_unitaryR (u : SU2) : fundamental u*star (fundamental u)=1 := u.val.property.2
theorem fund_det (u : SU2) : Matrix.det (fundamental u)=1 := u.property
theorem fund_mul (u v : SU2) : fundamental (u*v)=fundamental u*fundamental v := rfl
theorem fund_inv (u : SU2) : fundamental u⁻¹=star (fundamental u) := rfl

theorem fund_star_adjugate (u : SU2) : star (fundamental u)=Matrix.adjugate (fundamental u) := by
  have h : fundamental u * Matrix.adjugate (fundamental u)=1 := by
    rw [Matrix.mul_adjugate,fund_det,one_smul]
  calc
    star (fundamental u) = star (fundamental u)*1 := by rw [mul_one]
    _ = star (fundamental u) * (fundamental u * Matrix.adjugate (fundamental u)) := by rw [h]
    _ = Matrix.adjugate (fundamental u) := by rw [←mul_assoc,fund_unitaryL,one_mul]

theorem fundamental_form (u : SU2) :
    fundamental u = !![fundamental u 0 0,fundamental u 0 1;
      -star (fundamental u 0 1),star (fundamental u 0 0)] := by
  have h := fund_star_adjugate u
  rw [show star (fundamental u)=(fundamental u)ᴴ from rfl,Matrix.adjugate_fin_two] at h
  have h0 := congrArg (fun A : Mat2 => A 0 0) h
  have h1 := congrArg (fun A : Mat2 => A 1 0) h
  ext i j
  fin_cases i <;> fin_cases j <;> simp_all

theorem fundamental_trace_real (u : SU2) :
    Matrix.trace (fundamental u) = (traceReal (fundamental u):ℂ) := by
  have h := fundamental_form u
  have hd := congrArg (fun A : Mat2 => A 1 1) h
  simp [Matrix.trace,Fin.sum_univ_two,traceReal, hd]
  apply Complex.ext <;> simp [Complex.add_re,Complex.add_im]

theorem fundamental_add_star (u : SU2) : fundamental u+star (fundamental u)=
    (traceReal (fundamental u):ℂ) • (1:Mat2) := by
  rw [fund_star_adjugate,←fundamental_trace_real,Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.trace,Fin.sum_univ_two,Matrix.one_apply] <;> ring

theorem fundamental_trace_le (u : SU2) : traceReal (fundamental u)≤2 := by
  unfold traceReal Matrix.trace
  simp only [Fin.sum_univ_two,Complex.add_re]
  change (fundamental u 0 0).re+(fundamental u 1 1).re≤2
  have h0 := XuGap.ActualSU2HaarU01.unitary_entry_norm u.val 0 0
  have h1 := XuGap.ActualSU2HaarU01.unitary_entry_norm u.val 1 1
  change ‖fundamental u 0 0‖≤1 at h0
  change ‖fundamental u 1 1‖≤1 at h1
  linarith [Complex.re_le_norm (fundamental u 0 0),Complex.re_le_norm (fundamental u 1 1)]

theorem fundamental_chord_matrix (u : SU2) : star (1-fundamental u)*(1-fundamental u)=
    ((2-traceReal (fundamental u):ℝ):ℂ) • (1:Mat2) := by
  rw [star_sub,star_one,sub_mul,mul_sub,mul_sub,one_mul,mul_one,fund_unitaryL,one_mul]
  have he := fundamental_add_star u
  rw [show (1:Mat2)-fundamental u-(star (fundamental u)-1) =
    (2:ℂ) • (1:Mat2)-(fundamental u+star (fundamental u)) by
    rw [two_smul]; abel,he,←sub_smul]
  norm_cast

theorem fundamental_chord_sq (u : SU2) : ‖(1:Mat2)-fundamental u‖^2 =
    2-traceReal (fundamental u) := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (1-fundamental u)
  change ‖star (1-fundamental u)*(1-fundamental u)‖ =
    ‖(1:Mat2)-fundamental u‖*‖(1:Mat2)-fundamental u‖ at h
  rw [fundamental_chord_matrix,norm_smul,norm_one,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (fundamental_trace_le u))] at h
  rw [pow_two]
  exact h.symm

theorem fund_norm_one (u : SU2) : ‖fundamental u‖=1 := by
  have h:=Matrix.l2_opNorm_conjTranspose_mul_self (fundamental u)
  change ‖star (fundamental u)*fundamental u‖=
    ‖fundamental u‖*‖fundamental u‖ at h
  rw [fund_unitaryL,norm_one] at h
  nlinarith [norm_nonneg (fundamental u)]

theorem bump_chord_lt (u : SU2) (h : cutoffBump (fundamental u)≠0) :
    ‖(1:Mat2)-fundamental u‖<(1/240:ℝ) := by
  have hc : (240:ℝ)^2*(2-traceReal (fundamental u))<1 := by
    by_contra hn
    exact h (by simp [cutoffBump,hn])
  have hs:=fundamental_chord_sq u
  by_contra! hh
  nlinarith [norm_nonneg ((1:Mat2)-fundamental u)]

theorem collar_chord_lt (u : SU2) (h : collar (fundamental u)≠0) :
    ‖(1:Mat2)-fundamental u‖<(1/120:ℝ) := by
  have hv : ∃v : SU2, cutoffBump (fundamental v)*
      cutoffBump (star (fundamental u)*fundamental v)≠0 := by
    by_contra! hn
    apply h
    simp [collar,hn]
  obtain ⟨v,hv⟩ := hv
  have hv1 := bump_chord_lt v (left_ne_zero_of_mul hv)
  have hv2 : cutoffBump (fundamental (u⁻¹*v))≠0 := by
    rw [fund_mul,fund_inv]
    exact right_ne_zero_of_mul hv
  have hv3 := bump_chord_lt (u⁻¹*v) hv2
  have he : fundamental v-fundamental u =
      fundamental u*(fundamental (u⁻¹*v)-1) := by
    rw [fund_mul,fund_inv,mul_sub,←mul_assoc,fund_unitaryR,one_mul,mul_one]
  calc
    ‖(1:Mat2)-fundamental u‖ = ‖(1-fundamental v)+(fundamental v-fundamental u)‖ := by
      congr 1
      abel
    _ ≤ ‖(1:Mat2)-fundamental v‖+‖fundamental v-fundamental u‖ := norm_add_le _ _
    _ ≤ ‖(1:Mat2)-fundamental v‖+‖(1:Mat2)-fundamental (u⁻¹*v)‖ := by
      rw [he]
      apply add_le_add_left
      calc
        _ ≤ ‖fundamental u‖*‖fundamental (u⁻¹*v)-1‖ := norm_mul_le _ _
        _ = ‖(1:Mat2)-fundamental (u⁻¹*v)‖ := by rw [fund_norm_one,one_mul,norm_sub_rev]
    _ < 1/120 := by linarith

def plaquetteGroup {n : ℕ} [NeZero n] (U : Config n) (x : Site n) (μ ν : Fin 4) : SU2 :=
  U (x,μ)*U (advance x μ,ν)*(U (advance x ν,μ))⁻¹*(U (x,ν))⁻¹

theorem plaquette_group_matrix {n : ℕ} [NeZero n] (U : Config n) (x : Site n) (μ ν : Fin 4) :
    fundamental (plaquetteGroup U x μ ν)=plaquette U x μ ν := by
  simp [plaquetteGroup,plaquette,fund_mul,fund_inv]

theorem actual_plaquette_admitted {n : ℕ} [NeZero n] (β : ℝ) (U : Config n)
    (h : gaugeDensity β U≠0) (x : Site n) (μ ν : Fin 4) (hμν : μ<ν) :
    ‖(1:Mat2)-plaquette U x μ ν‖<(1/120:ℝ) := by
  unfold gaugeDensity at h
  have hx := Finset.prod_ne_zero_iff.mp h x (Finset.mem_univ x)
  have hμ := Finset.prod_ne_zero_iff.mp hx μ (Finset.mem_univ μ)
  have hν := Finset.prod_ne_zero_iff.mp hμ ν (Finset.mem_univ ν)
  simp only [if_pos hμν,plaquetteWeight] at hν
  have hc : collar (plaquette U x μ ν)≠0 := right_ne_zero_of_mul hν
  rw [←plaquette_group_matrix] at hc ⊢
  exact collar_chord_lt _ hc

#print axioms actual_plaquette_admitted
#print axioms collar_chord_lt
#print axioms fund_unitaryL
#print axioms fund_det
#print axioms fundamental_form
#print axioms fundamental_trace_real
#print axioms fundamental_chord_sq
end
end XuGap.ActualU1GaugeAdmissionU01

-- Explicit audit-only public helper reports; original proof bodies unchanged.
#print axioms XuGap.ActualU1GaugeAdmissionU01.bump_chord_lt
#print axioms XuGap.ActualU1GaugeAdmissionU01.fund_inv
#print axioms XuGap.ActualU1GaugeAdmissionU01.fund_mul
#print axioms XuGap.ActualU1GaugeAdmissionU01.fund_norm_one
#print axioms XuGap.ActualU1GaugeAdmissionU01.fund_star_adjugate
#print axioms XuGap.ActualU1GaugeAdmissionU01.fund_unitaryR
#print axioms XuGap.ActualU1GaugeAdmissionU01.fundamental_add_star
#print axioms XuGap.ActualU1GaugeAdmissionU01.fundamental_chord_matrix
#print axioms XuGap.ActualU1GaugeAdmissionU01.fundamental_trace_le
#print axioms XuGap.ActualU1GaugeAdmissionU01.plaquette_group_matrix
