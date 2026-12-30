import PairedWords.Averaging
import LatticeMove.ReflectSmear

/-! Finite lists of profile derivatives at each site. The local coefficients may depend on the label, the site and both cutoffs. -/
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
variable {D : Notes tr} {i : ℕ} {μ : Fin 4} {δ : ℝ} {p q u v w : Word} {A : Set Label}
open scoped ComplexConjugate
variable {𝒰 : Ultrafilter ℕ}
variable {R : ℝ} {V : Label} {f : Test} {v : E4}
open LatticeMove
variable {s : Direction} {N m : ℕ} {z : ScalarMap}
open TwistedVacuum
variable {n : ℕ} [NeZero n]

structure JetTable (n : ℕ) where
  orders : Label → Finset (List (Fin 4))
  entry : Label → Site n → List (Fin 4) → ℂ

def JetTable.average (K : JetTable n) : JetTable n where
  orders := K.orders
  entry V _ γ := cellMean (fun x => K.entry V x γ)

abbrev TableFamily (tr : Trajectory) := ∀ i N, JetTable (tr.size i N)

def sampleScalar (K : TableFamily tr) : ScalarMap :=
  fun i N V f => (tr.a N ^ 4 : ℂ) * ∑ x : Site (tr.size i N), ∑ γ ∈ (K i N).orders V,
    (K i N).entry V x γ * profile γ f (tr.pos i N x)

theorem eval_cont (γ : List (Fin 4)) (x : E4) : Continuous (fun f => profile γ f x) := by
  have c : Continuous (profile γ) := by
    induction γ with
    | nil => exact continuous_id
    | cons a l ih => exact (SchwartzMap.pderivCLM ℂ _).continuous.comp ih
  exact ((BoundedContinuousFunction.continuous_eval_const (x := x)).comp
    (SchwartzMap.toBoundedContinuousFunctionCLM ℂ E4 ℂ).continuous).comp c

theorem sample_cont (K : TableFamily tr) (i N : ℕ) (V : Label) :
    Continuous (sampleScalar K i N V) := by
  unfold sampleScalar
  exact continuous_const.mul (continuous_finset_sum _ fun _ _ =>
    continuous_finset_sum _ fun _ _ => continuous_const.mul (eval_cont _ _))

theorem sample_linear (K : TableFamily tr) (i N : ℕ) (V : Label) :
    IsLinearMap ℂ (sampleScalar K i N V) := by
  constructor
  · intro f g
    simp only [sampleScalar,profile_add,SchwartzMap.add_apply,mul_add,Finset.sum_add_distrib]
  · intro c f
    simp only [sampleScalar,profile_smul,SchwartzMap.smul_apply,smul_eq_mul,
      mul_left_comm _ c,← Finset.mul_sum]

theorem sample_regular (K : TableFamily tr) (D : Notes tr) (i : ℕ) (V : Label) :
    ScalarRegular (resetScalar D (sampleScalar K)) i V :=
  fun N => ⟨sample_linear K i N V,sample_cont K i N V⟩

#print axioms PairedWords.JetTable
#print axioms PairedWords.JetTable.average
#print axioms PairedWords.TableFamily
#print axioms PairedWords.sampleScalar
#print axioms PairedWords.eval_cont
#print axioms PairedWords.sample_cont
#print axioms PairedWords.sample_linear
#print axioms PairedWords.sample_regular

end PairedWords
end
