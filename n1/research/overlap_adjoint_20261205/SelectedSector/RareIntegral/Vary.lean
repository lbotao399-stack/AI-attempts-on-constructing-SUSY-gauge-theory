import RareIntegral.Fiber

/-! One speed controls every selection. Coefficients, displacements and noise are evaluated on the same sample in every factor. -/
namespace XuGap.RareIntegral
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open Guarded (Record remote picks branches edges fiber fresh)
open ProtectedIntegral (Plan Coefficient Form amplitude sample shield assemble bill)
open MovingIntegral (Input)
open Filter Topology MeasureTheory
open WickJets (priced)
open scoped ContDiff
variable {J T Seed : Type} {s : Finset J} {d N : ℕ} {R t : ℝ}
    (p : Plan s (Fin d)) (blocked : Seed → Finset T) (rows : Fin d → Record T J)
    (a : Coefficient p) (U : Input s) (v z : J → Fin 3 → ℝ)
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
    {x : E} {S : Set (I → ℝ)} {A D L : ℝ} {cap : Fin d → ℝ}
    (u : S → Input s) (V Z : S → E → J → Fin 3 → ℝ)
    (mz : ∀ i, Measurable (fun y => sample p a i (u y)))
    (mv : ∀ j w, Continuous (fun y => V y w j))
    (mg : ∀ w j, Measurable (fun y => Z y w j))
    (hr : 0 < R) (ht : 0 < t) (ha : 0 ≤ A) (hd : 0 ≤ D) (hl : 0 ≤ L)
    (hb : ∀ i, 0 ≤ cap i)
    (bd : ∀ i y, p.kind i = .exponent → ‖sample p a i (u y)‖ ≤ cap i)
    (physical : ∀ᶠ w in 𝓝 x, ∀ j, ∀ y, HeldChart.speed N w t L (fun r => V y r j))
    (noise : ∀ᶠ w in 𝓝 x, ∀ y j, HeldChart.speed N w A D (fun r => Z y r j))

def shieldRate (N : ℕ) (L : ℝ) (i : Fin d) :=
  (p.uses i).card * ProtectedIntegral.charge N L (ProtectedIntegral.cost N (p.width i))

def totalRate (N : ℕ) (R A D L : ℝ) (cap : Fin d → ℝ) :=
  ∑ i, cost d (rows i).guards.length N (p.kind i) R A D (shieldRate p N L i) (cap i)

include hl in
theorem shield_nn (N : ℕ) (i : Fin d) : 0 ≤ shieldRate p N L i :=
  mul_nonneg (Nat.cast_nonneg _) (ProtectedIntegral.charge_nn _ hl
    (ProtectedIntegral.cost_spec N (p.positive i)).1)

include hr ha hd hl hb in
theorem total_nn (N : ℕ) : 0 ≤ totalRate p rows N R A D L cap :=
  Finset.sum_nonneg fun i _ => (speed_nn hr ha hd (shield_nn p hl N i) (hb i) _ _ _).trans
    (cost_le _ hr ha hd (shield_nn p hl N i) (hb i) _ _ _)

omit [Fintype I] in
include ht hl physical in
theorem shield_price (i : Fin d) :
    ∀ᶠ w in 𝓝 x, ∀ y, priced N w (shieldRate p N L i) 1 (fun r => shield p t i (V y r)) := by
  filter_upwards [physical] with w h y
  exact ProtectedIntegral.combine (p.uses i) (fun j r =>
    ProtectedIntegral.cutoff (p.width i) t (V y r j)) (fun j _ =>
      ProtectedIntegral.price ht hl (ProtectedIntegral.cost_spec N (p.positive i)) (h j y))

include mz mv mg hr ht ha hd hl hb bd physical noise in
theorem vary (b : picks rows) :
    KernelJets.Variation N x (totalRate p rows N R A D L cap)
      (fun y => bill p a (u y) * weight p blocked rows (Z y x) R b)
      (fun y w => selected p blocked rows a (u y) (V y w) (Z y w) R t b) := by
  unfold totalRate bill weight selected
  simp only [← Finset.prod_mul_distrib]
  apply KernelJets.product
  intro i _
  refine variation (p.kind i) (remote blocked (rows i)) (fun y => sample p a i (u y))
    (fun y w => shield p t i (V y w)) (fun y w => guard (rows i) (Z y w)) (mz i) ?_
    (fun w j => mg w ((rows i).guards.get j)) hr ha hd (shield_nn p hl N i) (hb i) (bd i)
    (noise.mono fun _ h y j => h y ((rows i).guards.get j))
    (shield_price p V ht hl physical i) d (b i)
  exact fun w => Finset.measurable_prod _ fun j _ =>
    ((ProtectedIntegral.smooth _ _).continuous.comp (mv j w)).measurable

end
end XuGap.RareIntegral
#print axioms XuGap.RareIntegral.shieldRate
#print axioms XuGap.RareIntegral.totalRate
#print axioms XuGap.RareIntegral.shield_nn
#print axioms XuGap.RareIntegral.total_nn
#print axioms XuGap.RareIntegral.shield_price
#print axioms XuGap.RareIntegral.vary
