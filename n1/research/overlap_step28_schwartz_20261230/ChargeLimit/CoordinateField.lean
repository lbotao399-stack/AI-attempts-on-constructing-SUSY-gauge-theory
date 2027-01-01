import ChargeLimit.CoordinatePatch

/-! The same analytic coordinates cover an entire product neighborhood, with sup and unnormalized square bounds independent of the number of edges. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Coordinates
open Tree (Vec Mat)
variable {g h : SU2} {u v : Vec}

open Force (chord)
open Forest (linkSq)
variable {V : GaugeField N} {U : GaugeField (N*2)}

def data (V : GaugeField N) : Tree.Links N := fun a d x => log (V (x,d)) a

def Inside (V : GaugeField N) (d : ℝ) := ∀ e, chord (V e) < d

lemma inside (h : linkSq chord V < δ^2) (hd : 0 < δ) : Inside V δ := by
  intro e
  exact lt_of_pow_lt_pow_left₀ 2 hd.le ((Forest.link_le V e).trans_lt h)

variable (P : Patch r)

lemma realize (h : Inside V P.width) : Tree.lift (data V) 1 = V := by
  funext e
  exact (P.read (V e) (h e)).1

lemma norm_le (h : Inside V P.width) : ‖data V‖ ≤ r := by
  have hr : 0 ≤ r :=
    (norm_nonneg _).trans (P.read _ (h (0,0))).2.1
  refine (pi_norm_le_iff_of_nonneg hr).mpr fun a =>
    (pi_norm_le_iff_of_nonneg hr).mpr fun d =>
      (pi_norm_le_iff_of_nonneg hr).mpr fun x => ?_
  exact (norm_le_pi_norm (log (V (x,d))) a).trans (P.read _ (h (x,d))).2.1

lemma field_norm (h : Inside U P.width) : ‖encode (data U)‖ ≤ r := by
  have hr : 0 ≤ r :=
    (norm_nonneg _).trans (P.read _ (h (0,0))).2.1
  exact (pi_norm_le_iff_of_nonneg hr).mpr fun i =>
    (norm_le_pi_norm (log (U i.1)) i.2).trans (P.read _ (h i.1)).2.1

lemma field_eq (h : Inside U P.width) : field (encode (data U)) = U := realize P h

theorem mass_le (h : Inside V P.width) :
    Forest.mass (data V) ≤ 3 * P.C^2 * linkSq chord V := by
  have he (a : Fin 3) : Whitney.edgeMass (data V a) ≤ P.C^2 * linkSq chord V := by
    unfold Whitney.edgeMass Whitney.mass linkSq
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    rw [← mul_pow]
    have hu := (norm_le_pi_norm (log (V (x,d))) a).trans (P.read _ (h (x,d))).2.2
    rw [Real.norm_eq_abs] at hu
    exact sq_le_sq.mpr (hu.trans (le_abs_self _))
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun a _ => he a)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat,← mul_assoc] at hh
  exact hh

end Coordinates

end ChargeLimit.Chart
