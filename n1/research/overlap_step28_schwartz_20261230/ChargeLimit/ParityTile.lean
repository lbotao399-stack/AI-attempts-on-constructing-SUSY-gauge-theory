import ChargeLimit.FourthResidual

/-! The symmetric difference of a local Hessian is quadratic. Only six faces contribute to each output coordinate. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator
namespace ChargeLimit.BoxLaw

open Chart (Index Bounds hessian action here read slot line)
open FreeHessian (I idx)
open LocalResponse (steps Damped Core Coarse cross lift)
open Force (Face faces visits)
open Brascamp.Mesh (Lower Potential Regular Smooth mean covariance cost Centered)
variable {N : ℕ+} {c : SU2 → ℝ} {β r a b t s κ p q K M : ℝ}
variable {i j : I N} {x y z : Index N} {X Y Z : Chart.Field N} {f : Face N}
variable {u v w : Flat N} {W : Chart.Field N} {δ : ℝ}
variable {L : Bounds c} {F G : Flat N → ℝ} {C : ℝ}
open Chart (Box)
open FreeHessian (readL)
open Laplace.Probe (diff)
open FreeHessian (stars)
open Brascamp.Mesh (partialAt)
variable {d e : Coarse N}
variable {c' : SU2 → ℝ} {T : Setup c'} {η : ℝ}
open Brascamp.Mesh (domain density total moment)
open Laplace.Probe (turns Spins)
variable {P Q : Chart.Field N → ℝ}
open Laplace.Probe (Jet)
variable {B D : ℝ}
open Brascamp.Mesh (measurable_domain mean_mono mean_scale mean_const)
open Laplace.Probe (residual residual_smooth residual_vanishes)
variable {m : ℕ}
open Chart (Fiber Free seed sq)
variable {A : Tree.Links N} {j₀ : Fin 3}

lemma TileBound.symmetrize (m : TileBound M) {z : Box} (hz : ‖z‖ ≤ 1) (u v : Box) :
    |localH z u v + localH (-z) u v - 2*localH 0 u v| ≤
      2*M*‖z‖^2*‖u‖*‖v‖ := by
  have h := m.taylor hz u v
  have g := m.taylor (z:=-z) (by rwa [norm_neg]) u v
  rw [map_neg,neg_apply,neg_apply,norm_neg] at g
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2,(abs_le.mp g).1,(abs_le.mp g).2]

lemma hessian_star (X Y : Chart.Field N) (i : I N) :
    hessian wilson X Y (Chart.unit (idx N i)) =
      ∑ f ∈ stars i, localH (read f X) (read f Y) (read f (Chart.unit (idx N i))) := by
  rw [wilson_second]
  symm
  refine Finset.sum_subset (show stars i ⊆ faces N from fun _ hp => Force.on_face hp) ?_
  intro f hf hn
  have hv := mt FreeHessian.member.mpr (mt (FreeHessian.active hf).mpr hn)
  have hz : read f (Chart.unit (idx N i)) = 0 := congrArg Prod.snd (Chart.outside f hv)
  rw [hz,map_zero]

lemma TileBound.column_drift (m : TileBound M) (hx : ‖X‖ ≤ 1)
    (Y : Chart.Field N) (i : I N) :
    |hessian wilson X Y (Chart.unit (idx N i)) +
      hessian wilson (-X) Y (Chart.unit (idx N i)) -
      2*hessian wilson 0 Y (Chart.unit (idx N i))| ≤ 12*M*‖X‖^2*‖Y‖ := by
  simp only [hessian_star,← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _f ∈ stars i, 2*M*‖X‖^2*‖Y‖*1 := by
      refine Finset.sum_le_sum fun p _ => ?_
      have hi := (Chart.read_le p _).trans (Chart.unit_norm (idx N i))
      have hp := m.pos
      have hh := m.symmetrize ((Chart.read_le p X).trans hx) (read p Y)
        (read p (Chart.unit (idx N i)))
      refine hh.trans ?_
      gcongr
      · exact Chart.read_le _ _
      · exact Chart.read_le _ _
    _ = _ := by
      rw [Finset.sum_const,FreeHessian.stars_six,nsmul_eq_mul,Nat.cast_ofNat]
      ring

end ChargeLimit.BoxLaw
