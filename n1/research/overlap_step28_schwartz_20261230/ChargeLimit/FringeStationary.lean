import ChargeLimit.FringeSpin

/-! The linear term of each translated partition function vanishes in every ambient direction. -/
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

theorem Invariant.stationary (h : Invariant P) (hp : ContDiffAt ℝ 2 P 0) (X : Chart.Field N) :
    fderiv ℝ P 0 X = 0 := by
  have he (j : Spins) : fderiv ℝ P 0 ((turns N).act j X) = fderiv ℝ P 0 X := by
    have hh := along_first hp ((turns N).act j X)
    apply hh.unique
    apply (along_first hp X).congr_of_eventuallyEq
    filter_upwards with t
    rw [line,zero_add,← map_smul,h j,line,zero_add]
  have hh := congrArg (fderiv ℝ P 0) ((turns N).cancel X)
  rw [map_sum,map_zero] at hh
  simp only [he,Finset.sum_const,Finset.card_univ,show Fintype.card Spins = 4 by decide,
    nsmul_eq_mul,Nat.cast_ofNat] at hh
  linarith only [hh]

lemma Invariant.log_second (h : Invariant P) (hp : ContDiffAt ℝ 2 P 0)
    (hz : 0 < P 0) (X Y : Chart.Field N) :
    hessian (freeEnergy P) 0 X Y = -(hessian P 0 X Y / P 0) := by
  rw [BoxLaw.log_second hp hz.ne',h.stationary hp X,zero_div,zero_mul,zero_sub]

lemma Region.original (R : Region L r β) (N : ℕ+) :
    0 < partition r β (0:Chart.Field N) := by
  rw [partition_zero]
  exact (R.law N).positive R.pos

theorem Region.log_second (R : Region L r β) (X Y : Chart.Field N) :
    hessian (freeEnergy (partition r β)) 0 X Y =
      -(hessian (partition r β) 0 X Y / partition r β (0:Chart.Field N)) :=
  ((inv_boltz β N).slice R.pos).log_second (R.part_smooth N) (R.original N) X Y

theorem Fit.log_second (J : Fit η r) (h : Profile η c) (β : ℝ) (X Y : Chart.Field N) :
    hessian (freeEnergy (confined r β c)) 0 X Y =
      -(hessian (confined r β c) 0 X Y / confined r β c (0:Chart.Field N)) :=
  ((inv_marked h.valid β N).slice J.pos).log_second
    (confined_smooth h.valid J.pos J.le_one β N) (J.positive h N β) X Y

end ChargeLimit.BoxLaw
