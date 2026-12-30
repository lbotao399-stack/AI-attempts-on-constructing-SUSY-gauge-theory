import XuGap.Sprint170Localization

/-! Sum the two sectors separately, after physical localization.
All constants except the initial column cost j are independent of
the source radius. Both budgets are quadratic in j. -/
noncomputable section
namespace XuGap.Sprint170
open Finset XuGap.Sprint22 XuGap.Sprint103

def spacePrice (m B C : ℕ) (T : ℝ) := coverPrice B C * (m : ℝ)^4 * T

def tailPrice (m B C : ℕ) (T P D b β : ℝ) :=
  spacePrice m B C T * (150^8 * pairPrice P D b + charge 1 P D β)

variable {F : Type*} [NormedAddCommGroup F]
  {d m L B C s N t : ℕ} [NeZero d] [NeZero m] [NeZero L]
  {T P D a b β j : ℝ} {lo hi : Costs} {x : ℕ → ℝ}

theorem sector {u : F} {W f R U K : ℝ}
    (hT : 0 ≤ T) (hf : 0 ≤ f) (hU : 0 ≤ U)
    (hloc : Localized u d (m * L^s) B C W (T * f))
    (hw : W ≤ U * R^s)
    (hpay : ((L : ℝ)^s)^4 * f * R^s ≤ K * (2 / (L : ℝ))^s) :
    ‖u‖ ≤ spacePrice m B C T * (K * U) * (2 / (L : ℝ))^s := by
  have hc := coverPrice_nonneg B C
  have ht := hloc.bound
  rw [Nat.cast_mul, Nat.cast_pow, mul_pow] at ht
  refine ht.trans ((mul_le_mul_of_nonneg_left hw (by positivity)).trans ?_)
  calc
    _ = spacePrice m B C T * U * (((L : ℝ)^s)^4 * f * R^s) := by
      unfold spacePrice
      ring
    _ ≤ spacePrice m B C T * U * (K * (2 / (L : ℝ))^s) :=
      mul_le_mul_of_nonneg_left hpay (by unfold spacePrice; positivity)
    _ = _ := by ring

/-- The same mesh, radius and vacuum history are used for both sectors.
The two test norms are different, so their rooted scalar arrays are not
identified by a norm comparison. -/
theorem spatial_sum (hT : 0 ≤ T)
    (p : PairPass lo x N L j P D a b)
    (h : Chain hi N ((L : ℝ)^(-(1/100 : ℝ))) j P D β)
    (u v : ℕ → F)
    (small : ∀ s ∈ Ico t N, Localized (u s) d (m * L^s) B C (lo.W s) (T * sigma L s ^ 4))
    (large : ∀ s ∈ Ico t N, Localized (v s) d (m * L^s) B C (hi.W s) (T * higher L s)) :
    ∑ s ∈ Ico t N, (‖u s‖ + ‖v s‖) ≤
      tailPrice m B C T P D b β * j^2 * ((2 / (L : ℝ))^t / (1 - 2 / (L : ℝ))) := by
  have hL := p.large
  have hl : (0 : ℝ) < L := by linarith
  have hc := coverPrice_nonneg B C
  have hp := p.P0
  have hd := p.D0
  have hb := p.b0
  have he := h.B0
  have hq : 0 ≤ pairPrice P D b := by unfold pairPrice; positivity
  have hh : 0 ≤ charge 1 P D β := by unfold charge; positivity
  have step (s : ℕ) (hs : s ∈ Ico t N) :
      ‖u s‖ + ‖v s‖ ≤ tailPrice m B C T P D b β * j^2 * (2 / (L : ℝ))^s := by
    have hi' := (mem_Ico.mp hs).2
    have h1 := sector hT (by positivity) (by positivity) (small s hs)
      (p.scalar hi') (mesh_cancel hl s)
    have h2 : hi.W s ≤ charge 1 P D β * j^2 * ((L : ℝ)^(-(1/100 : ℝ)))^s := by
      refine (h.scalar hi').trans_eq ?_
      unfold charge
      ring
    have hf : 0 ≤ higher L s := by unfold higher; positivity
    have h3 := sector hT hf (by positivity) (large s hs) h2
      ((high_cancel hL s).trans_eq (one_mul _).symm)
    unfold tailPrice
    exact (add_le_add h1 h3).trans_eq (by ring)
  refine (sum_le_sum step).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left
    (geom_sum_Ico_le_of_lt_one (by positivity) ((div_lt_one hl).mpr hL))
    (by unfold tailPrice spacePrice; positivity)

end XuGap.Sprint170
end

#print axioms XuGap.Sprint170.sector
#print axioms XuGap.Sprint170.spatial_sum
