import FiniteTest

/-! The finite strict tests are complete for a minimal Cartan witness.
The existential matrix Q is allowed to have arbitrary complex entries. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

open Filter Topology
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

theorem tail_vanish : Tendsto remainderD atTop (𝓝 0) := by
  have p := (tendsto_pow_atTop_nhds_zero_of_lt_one rho_pos.le rho_lt).const_mul (256:ℝ)
  rw [mul_zero] at p
  exact p

theorem eventual_index_test (W : WilsonFrame I) (safe : Safe W.H) (r : ℤ)
    (idx : (W.chir * (1 - W.overlap)).trace = (r:ℂ)) :
    ∀ᶠ k in atTop, IndexTest W r k := by
  have lim := (tail_vanish.const_mul (2 * (Fintype.card I:ℝ)))
  rw [mul_zero] at lim
  filter_upwards [lim.eventually (gt_mem_nhds zero_lt_one)] with k hk
  let X := W.chir * (W.overlap - truncD W k)
  have x : ‖X‖ ≤ remainderD k := by
    unfold X
    rw [chir_norm_left]
    exact trunc_error W safe k
  have bound : ‖X.trace‖ ≤ (Fintype.card I:ℝ) * remainderD k := by
    rw [Matrix.trace]
    apply (norm_sum_le_of_le _ (n:=fun _ => remainderD k)
      (fun i _ => (norm_entry X i i).trans x)).trans
    simp
  rw [IndexTest,← idx,← Matrix.trace_sub,← mul_sub,sub_sub_sub_cancel_left]
  change 2 * (Fintype.card I:ℝ) * remainderD k < 1 at hk
  change _ + ‖X.trace‖ < _
  linarith

theorem eventual_pin_test (W : WilsonFrame I) (safe : Safe W.H)
    (i : I) (h : (W.overlap + Matrix.single i i 1).det ≠ 0) :
    ∃ Q : Op I, ∀ᶠ k in atTop, PinTest W i Q k := by
  let M := W.overlap + Matrix.single i i (1:ℂ)
  let Q := M⁻¹
  have inv : Q * M = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h)
  refine ⟨Q,?_⟩
  have lim := tail_vanish.const_mul (2 * ‖Q‖)
  rw [mul_zero] at lim
  filter_upwards [lim.eventually (gt_mem_nhds zero_lt_one)] with k hk
  have bound := (norm_mul_le Q (W.overlap - truncD W k)).trans
    (mul_le_mul_of_nonneg_left (trunc_error W safe k) (norm_nonneg Q))
  have diff : 1 - Q * (truncD W k + Matrix.single i i 1) = Q * (W.overlap - truncD W k) := by
    nth_rw 1 [← inv]
    rw [← mul_sub]
    unfold M
    rw [add_sub_add_right_eq_sub]
  rw [PinTest,diff]
  change 2 * ‖Q‖ * remainderD k < 1 at hk
  linarith

theorem certificate_iff {N : Side} (l : Label) (e : Order N) (hn : 20 ≤ N.val)
    (α δ : Axis → ℝ) :
    kernelDim (magnetic N l α) 0 = 2 ↔
    ∃ (k : ℕ) (p : ℤ) (i : LineSite N) (Q : Op (LineSite N)),
      IndexTest (firstLine N l δ) (1+2*p) k ∧ PinTest (firstLine N l α) i Q k := by
  constructor
  · intro dim
    have one : chargedCount N l α = 1 := by rw [magnetic_count _ _ _ hn] at dim; omega
    have par : (chargedCount N l α : ℤ) % 2 = chargedIndex N l α % 2 :=
      charged_parity _ (magnetic_cap N l α hn) e
    rw [charged_holonomy l e hn α δ] at par
    obtain ⟨p,hp⟩ : ∃ p : ℤ, chargedIndex N l δ = 1+2*p :=
      ⟨chargedIndex N l δ / 2,by omega⟩
    have idx : ∀ᶠ k in atTop, IndexTest (firstLine N l δ) (1+2*p) k := by
      rw [← hp]
      exact eventual_index_test _ ((magnetic_safe N l δ hn).2.2 _) _
        (line_trace_index _ (magnetic_cap N l δ hn) _)
    obtain ⟨i,hi⟩ := (line_coordinate_iff _ (magnetic_cap N l α hn) (0,0)).mp one.le
    obtain ⟨Q,hq⟩ := eventual_pin_test _ ((magnetic_safe N l α hn).2.2 _) i hi
    obtain ⟨k,hk,hm⟩ := (idx.and hq).exists
    exact ⟨k,p,i,Q,hk,hm⟩
  rintro ⟨k,p,i,Q,idx,pin⟩
  have eq : chargedIndex N l δ = 1+2*p :=
    trunc_index _ ((magnetic_safe N l δ hn).2.2 _) k _ _
      (line_trace_index _ (magnetic_cap N l δ hn) _) idx
  have d := trunc_nonsingular _ ((magnetic_safe N l α hn).2.2 _) i Q k pin
  have upper : chargedCount N l α ≤ 1 := single_test _ i i d
  exact (minimal_from_one_residue l e hn α δ ⟨p,eq⟩ (upper.trans (by decide))).2

#print axioms tail_vanish
#print axioms eventual_index_test
#print axioms eventual_pin_test
#print axioms certificate_iff
end Actual1655.EvenFlux
