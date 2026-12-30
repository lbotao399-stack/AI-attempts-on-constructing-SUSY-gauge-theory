import XuGap.FilledTickets
import XuGap.FilledFlow

/-!
# One-group arrays at the terminal level of the integration

Only this fixed level needs a price change without the mixed gain.
The extra factor depends on the terminal level and the size of
a single group.
-/

noncomputable section
open Real
namespace XuGap.Filled

variable {Λ ι : Type} {S : Scale} (O : Onset S)

def Onset.liftCost (t : ℕ) : ℝ := exp (S.p * S.H (max t O.start))

theorem Onset.lift_price (t : ℕ) (y : Entry Λ)
    (hy : (y.labels.card:ℝ) ≤ S.p) {ρ : ℝ} (hρ : 0 < ρ) :
    price (O.radius ρ 0) 0 y ≤ O.liftCost t * price (O.radius ρ t) 2 y := by
  have he : O.radius ρ 0 ≤ O.radius ρ t * exp (S.H (max t O.start)) := by
    rw [Onset.radius, Onset.radius, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
    exact mul_le_of_le_one_right hρ.le (exp_le_one_iff.mpr <| neg_nonpos.mpr (S.Hpos _))
  have hd := mul_le_mul_of_nonneg_right hy (S.Hpos (max t O.start))
  have hdeg := exp_le_exp.mpr hd
  calc
    _ ≤ price (O.radius ρ t * exp (S.H (max t O.start))) 0 y :=
      price_mono (O.radius_pos hρ _).le he le_rfl _
    _ = exp (y.labels.card * S.H (max t O.start)) * price (O.radius ρ t) 0 y := by
      unfold price
      rw [mul_pow, exp_nat_mul]
      ring
    _ ≤ _ := mul_le_mul hdeg (price_mono (O.radius_pos hρ _).le le_rfl
      (by norm_num) y) (price_nonneg (O.radius_pos hρ _).le 0 _) (exp_pos _).le

variable {O} [DecidableEq Λ] {Y : ℕ → Sheet Λ} {N t : ℕ} {G C ρ V : ℝ}
    {s : Finset ι} {x : ι → Entry Λ}

theorem Inputs.terminal (h : Inputs S O Y N G C)
    (hρ : 0 < ρ) (hr : ρ ≤ 1) (ht : t ≤ N)
    (A : Tickets s x (Y t) (Y t).localSet V)
    (hd : ∀ i ∈ s, ((x i).labels.card:ℝ) ≤ S.p) :
    ∑ i ∈ s, price (O.radius ρ 0) 0 (x i) ≤
      O.liftCost t * (V * (G*C*shell * ρ * exp (-S.a t))) := by
  have hb : 0 ≤ G*C*shell * ρ * exp (-S.a t) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h.hG h.hC)
      shell_pos.le) hρ.le) (exp_pos _).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (A.bill (h.single hρ hr ht) hb)
    (show 0 ≤ O.liftCost t from (exp_pos _).le))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => O.lift_price t _ (hd i hi) hρ

#print axioms XuGap.Filled.Onset.liftCost
#print axioms XuGap.Filled.Onset.lift_price
#print axioms XuGap.Filled.Inputs.terminal

end XuGap.Filled
