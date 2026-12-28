import SlotBudget

/-!
# Convergence of the undivided coefficient with the complete interaction exponential
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
variable [NeZero n] {U : Config n} {B D : ℝ} {s : Selection} {K : ℕ}
variable {d : Band U B} {T : BandSlope d}
open Matrix
variable {m : ℕ} {Z : Reading d m}

open Filter Topology
variable {u v w t : Fields n} {e b : ℝ} {z : Increments n}
variable {l : List (Fields n)} {f g : Site n → ℝ} {L : List Stencil}

def Increments.raw (z : Increments n) := wordTimes (z.first++z.extraFirst)
    (z.second++z.extraSecond) ++ z.joint

def seriesPart (P : WordSum n) (k : ℕ) :=
  wordScale ((Nat.factorial (k+1) : ℂ)⁻¹) (wordPower P (k+1))

omit [NeZero n] in
theorem part_bound {P : WordSum n} {r : ℝ} (a : 0 ≤ r) (b : wordCost r P ≤ 1/2) (k : ℕ) :
    wordCost r (seriesPart P k) ≤ (1/2:ℝ)^k := by
  have u := wordCost_pos a P
  have t : (Nat.factorial (k+1) : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos (k+1))
  rw [seriesPart,scale_cost,norm_inv,Complex.norm_natCast,power_cost]
  refine (mul_le_of_le_one_left (pow_nonneg u _) t).trans ((pow_le_pow_left₀ u b _).trans ?_)
  rw [pow_succ]
  exact mul_le_of_le_one_right (by positivity) (by norm_num)

theorem source_succ (Z : Reading d m) (l : List (Fields n)) (z : Increments n) (k : ℕ) :
    wordRead Z l (z.source (k+1)) - wordRead Z l (z.source k) =
      wordRead Z l (wordTimes z.raw (seriesPart z.interaction k)) := by
  rw [Increments.source,Increments.source,markedWords,markedWords,extraSeries,←List.append_assoc,
    right_add_read,add_sub_cancel_left]
  rfl

theorem series_exists (p : 0 ≤ D) (h : loops (seam U) (D*(n:ℝ)⁻¹^2))
    (g₀ : ready s B n K) (q : U ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4))
    (o : Ordered Z) (a : allowed d l) (four : l.length = 4)
    (small : wordCost (wordRadius d D s) z.interaction ≤ 1/2) :
    ∃ r : ℂ, Tendsto (fun k => wordRead Z l (z.source k)) atTop (𝓝 r) := by
  apply cauchySeq_tendsto_of_complete
  let M := Z.D.det.re * (zeroCost D B d.A^4 * (n:ℝ)⁻¹^8 * wordCost (wordRadius d D s) z.raw)
  refine cauchySeq_of_le_geometric (1/2) M (by norm_num) (fun k => ?_)
  rw [dist_comm,dist_eq_norm]
  change ‖wordRead Z l (z.source (k+1))-wordRead Z l (z.source k)‖ ≤ _
  rw [source_succ]
  have c := determinant_nonnegative o
  have r := wordRadius_nonneg p d s
  have u := wordCost_pos r z.raw
  refine (wordRead_estimate p h g₀ q o l a four (wordTimes z.raw (seriesPart z.interaction k))).trans ?_
  rw [wordCost_mul,←mul_assoc (zeroCost _ _ _ ^ 4 * _),←mul_assoc]
  exact mul_le_mul_of_nonneg_left (part_bound r small k) (show 0 ≤ M by unfold M; positivity)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.part_bound
#print axioms XuGap.MagneticGrid.source_succ
#print axioms XuGap.MagneticGrid.series_exists
