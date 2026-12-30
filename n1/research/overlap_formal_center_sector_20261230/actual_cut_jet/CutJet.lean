import LimitBalance
import JetPath
import JetVelocity
import JetSolve
import JetBlock
import CutEntry

/-! Quadratic lifting of the actual periodic-color block on the seven cut paths. -/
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

theorem cut_jet (N : Side) (l : Label) (hn : 2 ≤ N.val) (exc : exceptional l = true) :
    Tendsto (fun t:ℝ => ((t:ℂ)^2)⁻¹ • reduced N l t) (𝓝[≠] 0)
      (𝓝 (cutS2 N (blockL l) (axisA l) (axisB l))) := by
  let X := cutBasis N l
  let v := fun t => (shifted X (curve N l t))⁻¹ * X
  have unit : Xᴴ * X = 1 := unit_column _ _ _
  have hf := path_first N l exc
  have hb := path_star_first N l exc
  have orth := velocity_perp N l exc
  have hu := solve_first N l exc (velocity N l) (path_cont N l) hf hb orth
    (actual_velocity N l hn exc)
  have s := balance_limit (jetA N l) X (jetY N l) (velocity N l) v _
    (path_cont N l) hf hb hu orth (actual_skew N l hn exc)
  have c : Continuous (fun M : Op (Model N) => M.det) := continuous_id.matrix_det
  have d : ContinuousAt (fun t => shifted X (curve N l t)) 0 :=
    (pauliD_curve N l).add continuousAt_const
  have reg : ∀ᶠ t in 𝓝[≠] (0:ℝ), (shifted X (curve N l t)).det ≠ 0 :=
    ((c.continuousAt.comp d).eventually_ne (cut_regularized N l exc).2.1).filter_mono
      nhdsWithin_le_nhds
  apply s.congr'
  filter_upwards [reg, (polarR_curve_safe N l).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t hr hs ht
  have eq : reduced N l t = 1-Xᴴ*v t := by rw [reduced,small,Matrix.mul_assoc]
  exact (reduced_balance (jetA N l t) X (v t) (reduced N l t) unit eq t ht (path_skew N l exc t)
    (small_gw (curve N l t) X hs hr unit) (small_skew (curve N l t) X hs hr)).symm

theorem cut_entry_limit (N : Side) (l : Label) (hn : 2 ≤ N.val)
    (exc : exceptional l = true) (i j : SpinIdx) :
    Tendsto (fun t:ℝ => ((t:ℂ)^2)⁻¹ * reduced N l t i j) (𝓝[≠] 0)
      (𝓝 (cutS2 N (blockL l) (axisA l) (axisB l) i j)) := by
  have c : Continuous (fun M : Op SpinIdx => M i j) := continuous_id.matrix_elem i j
  exact (c.tendsto _).comp (cut_jet N l hn exc)

theorem cut_det_near (N : Side) (l : Label) (hn : 2 ≤ N.val) (exc : exceptional l = true) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), (reduced N l t).det ≠ 0 := by
  have sz := (cut_spec l exc).1
  have hL := Finset.card_pos.mp (show 0 < (blockL l).card by omega)
  have det := cutS2_det N _ (axisA l) (axisB l) hn hL
  have c : Continuous (fun M : Op SpinIdx => M.det) := continuous_id.matrix_det
  have h := (c.tendsto _).comp (cut_jet N l hn exc)
  filter_upwards [h.eventually (eventually_ne_nhds det)] with t ht
  intro z
  apply ht
  change (((t:ℂ)^2)⁻¹ • reduced N l t).det = 0
  rw [Matrix.det_smul,z,mul_zero]

theorem cut_entry_near (N : Side) (l : Label) (hn : 2 ≤ N.val) (exc : exceptional l = true) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), reduced N l t 0 2 ≠ 0 := by
  have h := cut_entry_limit N l hn exc 0 2
  filter_upwards [h.eventually (eventually_ne_nhds (cut_entry_nonzero N l hn exc))] with t ht
  intro z
  exact ht (by rw [z,mul_zero])

#print axioms cut_jet
#print axioms cut_entry_limit
#print axioms cut_det_near
#print axioms cut_entry_near
end Actual1655.EvenFlux
