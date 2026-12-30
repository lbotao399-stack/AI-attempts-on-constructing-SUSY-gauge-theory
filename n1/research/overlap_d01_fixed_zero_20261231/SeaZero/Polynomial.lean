import SeaFilter.Result
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Finite degree certificates in the real sea mass. A coefficient can be evaluated even where a matrix is singular. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaZero

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open Polynomial

def DegreeBound (d : ℕ) (f : ℝ → ℂ) : Prop :=
  ∃ p : ℂ[X], p.natDegree ≤ d ∧ ∀ m : ℝ, p.eval (m : ℂ) = f m

variable {d : ℕ} {g : ℝ → ℂ} {ι : Type*}

theorem constant_deg (c : ℂ) (d : ℕ) : DegreeBound d (fun _ => c) :=
  ⟨C c, by simp, fun _ => eval_C⟩

theorem linear_deg (a b : ℂ) : DegreeBound 1
    (fun m : ℝ => (m : ℂ) * a + ((1-m:ℝ) : ℂ) * b) := by
  refine ⟨C (a - b) * X + C b,
    natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp), ?_⟩
  intro m
  simp only [eval_add, eval_mul, eval_C, eval_X, Complex.ofReal_sub, Complex.ofReal_one]
  ring

theorem multiple_deg (c : ℂ) (h : DegreeBound d g) :
    DegreeBound d (fun m => c * g m) := by
  obtain ⟨p, hp, he⟩ := h
  refine ⟨C c * p, (natDegree_C_mul_le _ _).trans hp, fun m => ?_⟩
  rw [eval_mul, eval_C, he]

theorem sum_deg {f : ι → ℝ → ℂ} (b : Finset ι) (h : ∀ j, DegreeBound d (f j)) :
    DegreeBound d (fun m => ∑ j ∈ b, f j m) := by
  unfold DegreeBound at h
  choose p hp he using h
  refine ⟨∑ i ∈ b, p i, natDegree_sum_le_of_forall_le _ _ (fun i _ => hp i), ?_⟩
  intro m
  simp only [eval_finset_sum, he]

theorem product_deg {f : ι → ℝ → ℂ} [Fintype ι] (h : ∀ j, DegreeBound 1 (f j)) :
    DegreeBound (Fintype.card ι) (fun m => ∏ j, f j m) := by
  unfold DegreeBound at h
  choose p hp he using h
  refine ⟨∏ i, p i, (natDegree_prod_le _ _).trans ?_, ?_⟩
  · simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hp i)
  · intro m
    simp only [eval_prod, he]

theorem continuous_deg (h : DegreeBound d g) : Continuous g := by
  obtain ⟨p, _, he⟩ := h
  exact (show (fun m : ℝ => p.eval (m : ℂ)) = g from _root_.funext he) ▸
    (show Continuous (fun m : ℝ => p.eval (m : ℂ)) from
      p.continuous.comp Complex.continuous_ofReal)

#print axioms XuGap.SeaZero.DegreeBound
#print axioms XuGap.SeaZero.constant_deg
#print axioms XuGap.SeaZero.linear_deg
#print axioms XuGap.SeaZero.multiple_deg
#print axioms XuGap.SeaZero.sum_deg
#print axioms XuGap.SeaZero.product_deg
#print axioms XuGap.SeaZero.continuous_deg

end XuGap.SeaZero
