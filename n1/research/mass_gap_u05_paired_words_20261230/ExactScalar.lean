import PairedWords.Pointwise
import LatticeDag.Ordered.Mean

/-! The exact ordered one-point function is a continuous linear subtraction at each cutoff. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.ChargeWitness
variable {tr : Trajectory} {k : ℕ}

variable (D : Notes tr) (i N : ℕ) (V : Label)

theorem mean_expansion (f : Test) :
    meanO D.R i N V f =
      ∑ q : Slots D.R i N (fun _ : Fin 1 => V),
        LatticeDag.ChargeWitness.read D.R i N (fun _ : Fin 1 => V) f q *
          expect (tr.β i N) 0 (parts D i N (fun _ : Fin 1 => V) 0 (some q)) := by
  let W := fun _ : Fin 1 => V
  let A := fun q : Slots D.R i N W =>
    LatticeDag.ChargeWitness.read D.R i N W f q • parts D i N W 0 (some q)
  have ha (q) : A q ∈ Good (tr.size i N) :=
    (Good _).smul_mem _ (good_parts D i N W 0 (some q))
  have e : (fun U => order (D.R.smear i N V f U)) = ∑ q, A q := by
    funext U
    rw [Finset.sum_apply]
    exact resolve_smear D i N W 0 f U
  unfold meanO
  rw [e,expect_sum _ _ _ A ha]
  simp only [A,W,expect_smul]
  rfl

theorem mean_continuous : Continuous (meanO D.R i N V) := by
  simp_rw [funext (mean_expansion D i N V)]
  refine continuous_finset_sum _ fun q _ => Continuous.mul ?_ continuous_const
  have e : ∀ γ : List (Fin 4), Continuous (profile γ) := by
    intro γ
    induction γ with
    | nil => exact continuous_id
    | cons μ γ ih => exact (SchwartzMap.pderivCLM ℂ _).continuous.comp ih
  exact ((BoundedContinuousFunction.continuous_eval_const (x := (massless tr).pos i N q.1)).comp
    (SchwartzMap.toBoundedContinuousFunctionCLM ℂ E4 ℂ).continuous).comp (e q.2)

theorem mean_linear : IsLinearMap ℂ (meanO D.R i N V) := by
  constructor
  · intro f g
    simp only [mean_expansion,LatticeDag.ChargeWitness.read,profile_add,SchwartzMap.add_apply,
      add_mul,Finset.sum_add_distrib]
  · intro c f
    simp only [mean_expansion,LatticeDag.ChargeWitness.read,profile_smul,SchwartzMap.smul_apply,
      smul_eq_mul,Finset.mul_sum,mul_assoc]

#print axioms PairedWords.mean_expansion
#print axioms PairedWords.mean_continuous
#print axioms PairedWords.mean_linear

end PairedWords
end
