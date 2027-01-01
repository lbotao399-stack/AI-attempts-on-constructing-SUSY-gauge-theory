import ChargeLimit.HaarCocycle

/-! Translate the support of the averaging kernel exactly, including the boundary. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.LocalHaar

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Tree (Vec Mat)
open Chart (link)
open Chart.Coordinates (log ambient)
variable {x y : Links E} {u v : Space E} {a b d : ℝ}

open scoped ContDiff

namespace Regular.Core
variable {P : Regular E} (D : P.Core)

def window (u : Space E) := P.S.indicator (fun x => D.kernel x u)

lemma stay (hy : y ∈ closedBall (1:Links E) D.d) (hu : u ∈ P.U)
    (hx : x ∈ P.S) (h : D.k (shift x u) ≠ 0) : y * (put u)⁻¹ * x ∈ P.S := by
  have he := D.restrict y hy _ (D.where_k h)
  rw [← P.move x hx u hu,mul_inv_rev,mul_assoc y,mul_assoc,inv_mul_cancel,mul_one]
  exact he

lemma pull (hu : u ∈ P.U) (ht : put u ∈ closedBall (1:Links E) D.d) (x : Links E) :
    D.window u (put u*x) = D.window 0 x * jac (put u) u := by
  by_cases hk : D.k (shift x 0) = 0
  · simp only [window,Set.indicator,kernel,shift_value,hk,mul_zero,ite_self,zero_mul]
  have hs : put u * x ∈ P.S ↔ x ∈ P.S := by
    constructor
    · intro hh
      have he := D.stay (mem_closedBall_self D.pos.le) hu hh (by rwa [shift_value])
      simpa using he
    intro hh
    have he := D.stay ht (mem_closedBall_self P.pos.le) hh hk
    simpa using he
  by_cases hx : x ∈ P.S
  · have hh : put u ∈ P.S := closedBall_subset_closedBall D.le ht
    rw [window,window,indicator_of_mem (hs.mpr hx),indicator_of_mem hx,kernel,kernel,
      jac_comp hx hu hh,shift_value]
    ring
  rw [window,window,indicator_of_notMem (mt hs.mp hx),indicator_of_notMem hx,zero_mul]

end Regular.Core

end ChargeLimit.LocalHaar
