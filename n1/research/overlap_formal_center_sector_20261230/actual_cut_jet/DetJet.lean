import CutJet
import CutRoot

/-! Path orders eight and four for the determinant and the oriented Pfaffian. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

open Filter Topology
variable {N : Side}

def detJet (N : Side) (l : Label) : ℂ :=
  (shifted (cutBasis N l) (curve N l 0)).det *
    (cutS2 N (blockL l) (axisA l) (axisB l)).det

theorem detJet_ne (N : Side) (l : Label) (hn : 2 ≤ N.val) (exc : exceptional l = true) :
    detJet N l ≠ 0 := by
  have sz := (cut_spec l exc).1
  have hL := Finset.card_pos.mp (show 0 < (blockL l).card by omega)
  exact mul_ne_zero (cut_regularized N l exc).2.1
    (cutS2_det N _ (axisA l) (axisB l) hn hL)

theorem cut_det_jet (N : Side) (l : Label) (hn : 2 ≤ N.val) (exc : exceptional l = true) :
    Tendsto (fun t:ℝ => ((t:ℂ)^8)⁻¹ * (pauliD (curve N l t)).det) (𝓝[≠] 0)
      (𝓝 (detJet N l)) := by
  let X := cutBasis N l
  let S := fun t => shifted X (curve N l t)
  have c : Continuous (fun M : Op SpinIdx => M.det) := continuous_id.matrix_det
  have d : Continuous (fun M : Op (Model N) => M.det) := continuous_id.matrix_det
  have p : ContinuousAt S 0 := (pauliD_curve N l).add continuousAt_const
  have q : Tendsto (fun t => (S t).det) (𝓝[≠] (0:ℝ)) (𝓝 (S 0).det) :=
    (d.continuousAt.comp p).continuousWithinAt
  have h := (c.tendsto _).comp (cut_jet N l hn exc)
  apply (q.mul h).congr'
  filter_upwards [q.eventually (eventually_ne_nhds (cut_regularized N l exc).2.1)] with t reg
  change (S t).det * (((t:ℂ)^2)⁻¹ • reduced N l t).det = _
  rw [Matrix.det_smul,show Fintype.card SpinIdx = 4 by rfl,inv_pow,← pow_mul,
    det_reduce X (curve N l t) reg, mul_left_comm]
  rfl

theorem vacuum_square_zero (e : Order N) (U : Bkg N) (h : PlaqBound matter U (1/60))
    (n : ℕ) (even : N.val = 2*n) :
    (vacuum e U 0)^2 = (pauliD U).det := by
  rw [vacuum_square e U h n even, massive,zero_smul,zero_add,sub_zero,one_smul]
  exact Matrix.det_submatrix_equiv_self _ _

theorem cut_pf_jet (l : Label) (exc : exceptional l = true)
    (n : ℕ) (even : N.val = 2*n) (e : Order N) :
    0 < Real.sqrt ‖detJet N l‖ ∧
    Tendsto (fun t:ℝ => ((t:ℂ)^4)⁻¹ * vacuum e (curve N l t) 0)
      (𝓝[≠] 0) (𝓝 ((Real.sqrt ‖detJet N l‖ : ℝ) : ℂ)) := by
  have hn : 2 ≤ N.val := by
    have q : 0 < N.val := N.property
    rw [even] at q ⊢
    omega
  have cap : ∀ᶠ t in 𝓝[≠] (0:ℝ), PlaqBound matter (curve N l t) (1/60) := by
    filter_upwards [(cutPath_support 0 N (sideR l) (sideL l) (axisA l) (axisB l)).filter_mono
      nhdsWithin_le_nhds] with t ht
    exact support_cap 0 _ (faces_sym _ _ _) _ ht
  apply positive_root _ _ (detJet_ne N l hn exc)
  · filter_upwards [cap] with t hc
    have h := vacuum_interval e _ hc n even 0 le_rfl zero_le_one
    rw [Complex.ofReal_zero] at h
    exact scaled_nonneg _ _ ⟨h.1,h.2.1⟩
  apply (cut_det_jet N l hn exc).congr'
  filter_upwards [cap] with t hc
  rw [mul_pow,vacuum_square_zero e _ hc n even,inv_pow,← pow_mul]

#print axioms detJet_ne
#print axioms cut_det_jet
#print axioms vacuum_square_zero
#print axioms cut_pf_jet
end Actual1655.EvenFlux
