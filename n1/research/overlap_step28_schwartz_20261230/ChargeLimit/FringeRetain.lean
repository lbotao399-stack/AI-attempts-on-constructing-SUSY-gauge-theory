import ChargeLimit.FringeAverage

/-! The retained mass is bounded below by one minus the explicit cube tail probability. -/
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

lemma Profile.retain (h : Profile η c) (u : Flat N) :
    0 ≤ BoxLaw.retain c u ∧ BoxLaw.retain c u ≤ 1 := by
  unfold BoxLaw.retain cutoff
  exact ⟨Finset.prod_nonneg fun _ _ => h.valid.nonneg _,
    Finset.prod_le_one (fun _ _ => h.valid.nonneg _) (fun _ _ => h.cap _)⟩

lemma risk_pos (N : ℕ+) (β a : ℝ) : 0 < risk N β a := by
  unfold risk
  have := N.pos
  positivity

theorem Region.mass_error (R : Region L r β) (h : Profile η c') (ha : 0 < a)
    (hp : Plateau a c') (N : ℕ+) :
    |confined r β c' (0:Chart.Field N) / partition r β (0:Chart.Field N) - 1| ≤
      risk N β a := by
  have hf : Regular r (fun u : Flat N => retain c' u - 1) :=
    (retain_regular h.valid N r).sub (fun _ _ => continuousAt_const)
  have he := R.excursion ha hf zero_le_one (fun u _ => ?_) (fun u _ hu => ?_)
  · rw [R.sub (retain_regular h.valid N r) (fun _ _ => continuousAt_const),R.const,one_mul,
      ← mass_ratio] at he
    exact he
  · rw [abs_le]
    constructor <;> linarith only [(h.retain u).1,(h.retain u).2]
  · exact sub_eq_zero.mpr (hp ((embed_norm u).trans_lt hu))

theorem Setup.retained (T : Setup c) (hb : 1 ≤ β) (hs : risk N β T.a ≤ 1/2) :
    1/2 ≤ confined T.r β c (0:Chart.Field N) / partition T.r β (0:Chart.Field N) := by
  have he := (T.region hb).mass_error T.profile T.pos T.plateau N
  linarith only [(abs_le.mp he).1,hs]

end ChargeLimit.BoxLaw
