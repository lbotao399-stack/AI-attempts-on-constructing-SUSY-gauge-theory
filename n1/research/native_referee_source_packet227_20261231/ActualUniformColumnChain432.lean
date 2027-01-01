import ChargeCalibration.Transport
import Mathlib.Tactic

/-! Exact common-cost registration for original Charged powers(2)
and Short(21). Costs are selected before the history, and the unit
direction is obtained from the actual nonzero two-dimensional row,
not a newly normalized current. -/
noncomputable section
namespace ChargeCalibration
open scoped BigOperators
open Filter Topology

def directionOfColumn (z : Plane) (hz : z ≠ 0) : Direction where
  σ := z 0 / (‖z‖:ℂ)
  τ := z 1 / (‖z‖:ℂ)
  unit := by
    have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hs : ‖z‖^2 = ‖z 0‖^2+‖z 1‖^2 := by
      rw [EuclideanSpace.norm_eq,Fin.sum_univ_two,Real.sq_sqrt (by positivity)]
    simp only [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_pow]
    rw [← add_div,← hs,div_self (pow_ne_zero _ hp.ne')]

def frameOfColumn (z : Plane) (hz : z ≠ 0) (r h S : ℝ)
    (hr : 0<r) (hh : 0<h) (hS : 0<S) : Frame :=
  ⟨r,‖z‖,h,S,hr,norm_pos_iff.mpr hz,hh,hS⟩

theorem columnOfDirection (z : Plane) (hz : z ≠ 0) (r h S : ℝ)
    (hr : 0<r) (hh : 0<h) (hS : 0<S) :
    column (frameOfColumn z hz r h S hr hh hS) (directionOfColumn z hz) = z := by
  have hn : (‖z‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hz).ne'
  ext i
  fin_cases i <;>
    simp [column,frameOfColumn,directionOfColumn,vector,Complex.real_smul,hn,mul_div_cancel₀]

/-- Actual current coefficient chain before uniform constants are
chosen. B_q is the restriction of L^(7/2) M_q on the literal
two-current multiplicity plane, with common fixed basis. -/
structure ActualCurrentChain (History : Type*) (L : ℝ) where
  coeff : History → ℕ → Plane
  mesh spin curvature : History → ℕ → ℝ
  step : History → ℕ → Transfer
  nonzero : ∀ H q, coeff H q ≠ 0
  mesh_pos : ∀ H q, 0 < mesh H q
  spin_pos : ∀ H q, 0 < spin H q
  curvature_pos : ∀ H q, 0 < curvature H q
  spacing : ∀ H q, mesh H q = L * mesh H (q+1)
  transport : ∀ H q, coeff H q = Real.sqrt L • step H q (coeff H (q+1))
  initial : ∃ c > 0, ∀ H, c ≤ ‖coeff H 0‖^2/mesh H 0
  fixed_step_bound : ∀ q, ∃ C ≥ 1, ∀ H, ‖step H q‖^2 ≤ C
  late_uniform : ∀ ε > 0, ∃ J, ∀ H q, J ≤ q →
    ‖step H q-ContinuousLinearMap.id ℂ Plane‖ ≤ ε
  spin_uniform : ∀ ν > 0, ∃ C > 0, ∀ H q,
    (curvature H q)^2*(spin H q)^2 ≤ C*(L^ν)^q

def ActualCurrentChain.frame {History : Type*} {L : ℝ}
    (A : ActualCurrentChain History L) (H : History) (q : ℕ) : Frame :=
  frameOfColumn (A.coeff H q) (A.nonzero H q) (A.mesh H q) (A.spin H q)
    (A.curvature H q) (A.mesh_pos H q) (A.spin_pos H q) (A.curvature_pos H q)

def ActualCurrentChain.dir {History : Type*} {L : ℝ}
    (A : ActualCurrentChain History L) (H : History) (q : ℕ) : Direction :=
  directionOfColumn (A.coeff H q) (A.nonzero H q)

theorem ActualCurrentChain.column_eq {History : Type*} {L : ℝ}
    (A : ActualCurrentChain History L) (H : History) (q : ℕ) :
    column (A.frame H q) (A.dir H q) = A.coeff H q :=
  columnOfDirection _ _ _ _ _ _ _ _

/-- Uniform early J factors, late small deviations and spin costs
are all chosen from the original uniform source BEFORE selecting H. -/
theorem commonCosts_of_actual_chain {History : Type*} {L ν : ℝ}
    (hL : 1 < L) (hν : 0 < ν) (A : ActualCurrentChain History L) :
    ∃ k : Costs, k.L=L ∧ k.ν=ν ∧ ∀ H : History, Nonempty (Chain k) := by
  have hλ : 1 < L^ν := Real.one_lt_rpow hL hν
  have htol : 0 < Real.sqrt (L^ν)-1 := by
    nlinarith [Real.sq_sqrt (zero_le_one.trans hλ.le),Real.sqrt_nonneg (L^ν)]
  obtain ⟨J,hJ⟩ := A.late_uniform _ htol
  choose B hB using A.fixed_step_bound
  let U := 1+∑ q ∈ Finset.range J, B q
  have Uone : 1 ≤ U := by
    unfold U
    have hsum : 0 ≤ ∑ q ∈ Finset.range J, B q :=
      Finset.sum_nonneg fun q _ => zero_le_one.trans (hB q).1
    linarith
  have hU : ∀ H q, q<J → ‖A.step H q‖² ≤ U := by
    intro H q hq
    apply ((hB q).2 H).trans
    have hi : B q ≤ ∑ j ∈ Finset.range J, B j :=
      Finset.single_le_sum (fun j _ => zero_le_one.trans (hB j).1) (Finset.mem_range.mpr hq)
    unfold U
    linarith
  obtain ⟨c,hc,hc'⟩ := A.initial
  obtain ⟨S,hS,hS'⟩ := A.spin_uniform ν hν
  let k : Costs := ⟨L,ν,J,U,c,S,hL,hν,Uone,hc,hS⟩
  refine ⟨k,rfl,rfl,fun H => ⟨{
    frame:=A.frame H
    dir:=A.dir H
    step:=A.step H
    spacing:=A.spacing H
    transport:=?_
    start:=hc' H
    early:=hU H
    late:=hJ H
    spin:=hS' H }⟩⟩
  intro q
  simpa only [A.column_eq] using A.transport H q

end ChargeCalibration

#print axioms ChargeCalibration.columnOfDirection
#print axioms ChargeCalibration.commonCosts_of_actual_chain
