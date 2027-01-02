import TraceStrip
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Degree increments of the local Wilson trace

The j-th increment contains a single term of the inverse-square-root
series. Its radius grows linearly in j, while its operator norm decays
geometrically. Each increment can therefore pay for its own strip.
-/

namespace Paper.Reflection
open YM.CF YM.CF.Lat
open scoped Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
noncomputable section
variable {N : ℕ+}

def traceDiagonal (cut : Lattice N) (k : ℕ) (U : GaugeField (N*2))
    (x : Lattice N) : ℝ :=
  ∑ a : Fin 4 × Fin 3,
    (localTraceMatrix (hermitianWilson cut (fermionLinks U)) k (x,a) (x,a)).re

def traceIncrement (cut : Lattice N) (j : ℕ) (U : GaugeField (N*2))
    (x : Lattice N) : ℝ :=
  traceDiagonal cut (j+1) U x - traceDiagonal cut j U x

private theorem localTraceMatrix_series (A : FieldOp N) (k : ℕ) :
    localTraceMatrix A k = A * (((1/16:ℝ) • A) * rsApprox A k) := by
  rw [localTraceMatrix, approxP, smul_smul, show (2:ℝ)*(1/2) = 1 by norm_num,
    one_smul, add_sub_cancel_left]

theorem traceDiagonal_zero (cut : Lattice N) (U : GaugeField (N*2)) (x : Lattice N) :
    traceDiagonal cut 0 U x = 0 := by
  simp [traceDiagonal, localTraceMatrix_series, rsApprox]

theorem sum_traceIncrement (cut : Lattice N) (k : ℕ) (U : GaugeField (N*2))
    (x : Lattice N) :
    ∑ j ∈ Finset.range k, traceIncrement cut j U x = traceDiagonal cut k U x := by
  unfold traceIncrement
  rw [Finset.sum_range_sub (fun j => traceDiagonal cut j U x), traceDiagonal_zero, sub_zero]

theorem traceSite_increments (cut : Lattice N) (u : ℝ) (k : ℕ)
    (U : GaugeField (N*2)) (x : Lattice N) :
    traceSite cut u k U x =
      u/4 * (∑ j ∈ Finset.range k, traceIncrement cut j U x) - 6 * Real.log 2 := by
  rw [sum_traceIncrement]; rfl

theorem traceIncrement_local (cut : Lattice N) (j : ℕ) (x : Lattice N)
    {U V : GaugeField (N*2)}
    (h : YM.Lattice.Agrees (within x (4+2*j)) (fermionLinks U) (fermionLinks V)) :
    traceIncrement cut j U x = traceIncrement cut j V x := by
  have hd (k : ℕ) (hk : 2+k*2 ≤ 4+2*j) :
      traceDiagonal cut k U x = traceDiagonal cut k V x := by
    unfold traceDiagonal
    refine Finset.sum_congr rfl fun a _ => ?_
    exact congrArg Complex.re (((trace_locality cut k).weak hk).localU (x,a) (x,a)
      (fermionLinks U) (fermionLinks V) h)
  exact congrArg₂ (· - ·) (hd (j+1) (by omega)) (hd j (by omega))

theorem localTraceMatrix_increment (A : FieldOp N) (j : ℕ) :
    localTraceMatrix A (j+1) - localTraceMatrix A j =
      A * (((1/16:ℝ) • A) * rsTerm A j) := by
  rw [localTraceMatrix_series, localTraceMatrix_series, ← mul_sub, ← mul_sub,
    rsApprox, rsApprox, Finset.sum_range_succ, add_sub_cancel_left]

theorem localTraceMatrix_increment_bound (A : FieldOp N) (h : Safe A) (j : ℕ) :
    ‖localTraceMatrix A (j+1) - localTraceMatrix A j‖ ≤ 16 * rho^j := by
  have ha : ‖(1/16:ℝ) • A‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/16)]
    linarith only [h.bound]
  have ht : ‖((1/16:ℝ) • A) * rsTerm A j‖ ≤ rho^j :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ha).trans
      (rsTerm_bound h.good j))
  rw [localTraceMatrix_increment]
  exact (norm_mul_le _ _).trans (mul_le_mul h.bound ht (norm_nonneg _) (by norm_num))

/-- Using the single series coefficient avoids paying twice for an infinite tail. -/
theorem traceIncrement_abs (cut : Lattice N) (j : ℕ) (U : GaugeField (N*2))
    (h : Regular (fermionLinks U)) (x : Lattice N) :
    |traceIncrement cut j U x| ≤ 192 * rho^j := by
  have hs := band adjointHom (fermionLinks U) cut (plaq_regular _ h)
  rw [hermitian_is] at hs
  let A := hermitianWilson cut (fermionLinks U)
  let D := localTraceMatrix A (j+1) - localTraceMatrix A j
  have hd : ‖D‖ ≤ 16 * rho^j := localTraceMatrix_increment_bound A hs j
  unfold traceIncrement traceDiagonal
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _a : Fin 4 × Fin 3, 16 * rho^j := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans ((norm_entry D (x,a) (x,a)).trans hd)
    _ = 192 * rho^j := by simp [nsmul_eq_mul]; ring

/-- The total cost of the radii, summed with the decay of the coefficients. -/
theorem traceIncrement_geometric :
    HasSum (fun j : ℕ => (4+2*(j:ℝ)) * rho^j) ((4-2*rho)/(1-rho)^2) := by
  have hg := hasSum_geometric_of_lt_one rho_pos.le rho_lt
  have hd := hasSum_coe_mul_geometric_of_norm_lt_one (r:=rho)
    (by rw [Real.norm_of_nonneg rho_pos.le]; exact rho_lt)
  have he : (4-2*rho)/(1-rho)^2 = 4*(1-rho)⁻¹ + 2*(rho/(1-rho)^2) := by
    norm_num [rho]
  rw [he]
  simpa only [add_mul, mul_assoc] using (hg.mul_left 4).add (hd.mul_left 2)

theorem traceIncrement_geometric_bound (k : ℕ) :
    ∑ j ∈ Finset.range k, (4+2*(j:ℝ)) * rho^j ≤ (4-2*rho)/(1-rho)^2 := by
  have hp := rho_pos
  exact (traceIncrement_geometric.summable.sum_le_tsum (Finset.range k)
    (fun j _ => by positivity)).trans_eq traceIncrement_geometric.tsum_eq

/-- This estimate is for the strips of the individual increments. The
single strip of full radius used in traceStrip_abs is a different sum. -/
theorem traceIncrement_strips_bound (cut : Lattice N) (k : ℕ) (U : GaugeField (N*2))
    (h : Regular (fermionLinks U)) (a : Fin 4) :
    |∑ j ∈ Finset.range k, ∑ x ∈ traceStrip N a (4+2*j), traceIncrement cut j U x| ≤
      768 * (N.val:ℝ)^3 * ((4-2*rho)/(1-rho)^2) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (traceIncrement_geometric_bound k)
    (by positivity : 0 ≤ 768 * (N.val:ℝ)^3))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  let S := traceStrip N a (4+2*j)
  have hc : (S.card:ℝ) ≤ 4 * (4+2*(j:ℝ)) * (N.val:ℝ)^3 := by
    unfold S
    exact_mod_cast traceStrip_card N a (4+2*j)
  have hp := rho_pos
  calc
    _ ≤ ∑ _x ∈ S, 192 * rho^j :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun x _ => traceIncrement_abs cut j U h x)
    _ = (S.card:ℝ) * (192 * rho^j) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 4 * (4+2*(j:ℝ)) * (N.val:ℝ)^3 * (192 * rho^j) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

end
end Paper.Reflection
