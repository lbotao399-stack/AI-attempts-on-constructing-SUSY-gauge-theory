import ChargeLimit.StressScore

/-! Local second moment on the six plaquettes adjacent to a fine bond. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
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

def neighborhood (i : I N) (u : Flat N) := ∑ f ∈ stars i, ‖visible f u‖^2

lemma neighborhood_reg (r : ℝ) (i : I N) : Regular r (neighborhood i) :=
  fun _ _ => tendsto_finsetSum _ fun f _ => ((visible f).continuous.continuousAt.tendsto.norm.pow 2)

lemma Region.near (R : Region L r β) (i : I N) :
    avg r β (neighborhood i) ≤ 73728/β := by
  unfold neighborhood
  rw [R.finite_sum _ (g:=fun f u => ‖visible f u‖^2) (fun f _ _ _ =>
    (visible f).continuous.continuousAt.norm.pow 2)]
  refine (Finset.sum_le_sum fun f _ => R.face f).trans_eq ?_
  rw [Finset.sum_const,FreeHessian.stars_six,nsmul_eq_mul,Nat.cast_ofNat]
  ring

lemma star_sum (Y : Chart.Field N) (i : I N) (u : Flat N) :
    deviation Y (Chart.unit (idx N i)) u =
      ∑ f ∈ stars i, localChange f (read f Y) (read f (Chart.unit (idx N i))) u := by
  rw [deviation_eq]
  symm
  have hs : stars i ⊆ faces N := fun _ hp => Force.on_face hp
  apply Finset.sum_subset hs
  intro f hf hn
  have hv := mt FreeHessian.member.mpr (mt (FreeHessian.active hf).mpr hn)
  have hz : read f (Chart.unit (idx N i)) = 0 :=
    congrArg Prod.snd (Chart.outside f hv)
  simp [hz,localChange]

lemma local_bound (g : Core q K) (m : TileBound M) (hy : Damped q K x Y)
    (hu : ‖visible f u‖ ≤ 1) (hf : f ∈ stars i) :
    |localChange f (read f Y) (read f (Chart.unit (idx N i))) u| ≤
      M*(K/q) * q ^ steps x (idx N i) * ‖visible f u‖ := by
  have hq := g.pos
  have hm := m.pos
  have hk := g.scale
  have hv := FreeHessian.member.mp ((FreeHessian.active (Force.on_face hf)).mp hf)
  have ha : ‖read f Y‖ ≤ K/q * q^steps x (idx N i) := hy.read hq g.lt hk.le hv
  have hb := (Chart.read_le f _).trans (Chart.unit_norm (idx N i))
  refine (m.change hu _ _).trans ?_
  apply (mul_le_mul (mul_le_mul_of_nonneg_left ha
    (show 0 ≤ M * ‖visible f u‖ by positivity)) hb (norm_nonneg _) (by positivity)).trans_eq
  ring

end ChargeLimit.BoxLaw
