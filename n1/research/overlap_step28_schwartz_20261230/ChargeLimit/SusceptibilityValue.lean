import ChargeLimit.SusceptibilityLiteral
import ChargeLimit.SusceptibilityAlgebra

/-! The ordinary quadratic susceptibility differs from the positive
source coefficient by the explicitly known vacuum contribution. -/
noncomputable section
open Paper
open scoped Matrix
namespace ChargeLimit.Susceptibility
open ScalarMass (scalar moment pairsCount)
open Center (undo convertRaw delta append)
open Contact (C turn)
variable {N : ℕ+} {j : ℕ} {X : Grassmann N} {p q : Component N}

open ScalarMass (mean)
open Finite (IndexWindow)
variable {κ : SU2 → ℝ} {β : ℝ}

open Filter Ordered
open scoped Topology
open Separated (Slow Moments)
variable {P : Regulators} {k n : ℕ}

theorem identity (β : ℝ) (hc : IsCutoff κ) (hw : IndexWindow N κ) :
    susceptibility N β κ = ((2 * mean N β κ 2 - (pairsCount N:ℝ)^2 : ℝ):ℂ) := by
  have e : susceptibility N β κ =
      state N β hc ((scalar N - (pairsCount N:ℂ) • 1)^2) := by
    simp only [susceptibility,literal]
    rfl
  rw [e,square,map_add,map_sub,map_smul,map_smul,normalized,state_power,first_state β hc hw]
  norm_num [Nat.factorial,smul_eq_mul]
  ring

def Test (P : Regulators) :=
  Slow P (fun n => ‖susceptibility (P.N n) (P.β n) P.c‖)

theorem test_iff (h : P.Scaling) (hw : Window P) :
    Bound P 2 ↔ Volume P ∧ Test P := by
  let f := fun n => mean (P.N n) (P.β n) P.c 2
  let g := fun n => (pairsCount (P.N n):ℝ)
  constructor
  · intro hs
    have hv := volume_of_second h hw hs
    refine ⟨hv,vary (subtract_slow ((Slow.constant h 2).mul hs) (Slow.mul hv hv)).absolute ?_⟩
    filter_upwards [hw] with n hn
    rw [identity _ h.cutoff hn,Complex.norm_real,Real.norm_eq_abs,pow_two]
  rintro ⟨hv,ht⟩
  have hh := Slow.add ht (Slow.mul hv hv)
  apply hh.mono (Eventually.of_forall fun n => ScalarMass.mean_nonneg _ _ h.cutoff _)
  filter_upwards [hw] with n hn
  rw [identity _ h.cutoff hn,Complex.norm_real,Real.norm_eq_abs,pow_two]
  change f n ≤ |2*f n-g n*g n|+g n*g n
  linarith [le_abs_self (2*f n-g n*g n),ScalarMass.mean_nonneg (P.N n) (P.β n) h.cutoff 2]

end ChargeLimit.Susceptibility
