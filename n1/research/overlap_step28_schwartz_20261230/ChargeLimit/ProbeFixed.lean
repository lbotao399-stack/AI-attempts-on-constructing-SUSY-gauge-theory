import ChargeLimit.ProbeTransfer

/-! Finite-temperature susceptibility with a continuous divided difference at zero. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Insertion
variable {v : Space N → ℝ} {u : Mark N} {C a x l b y : ℝ}

variable (D : Expansion N c) {g : Mark N}

def difference (g : Mark N) (β t : ℝ) (F : Space N) :=
  Taylor.first g F + t * Taylor.rem g t F +
    g t F * (D.slope β t F + t * D.slope β t F ^ 2 * ratioExp (D.increment β t F))

lemma difference_joint (hg : Joint g) (hf : Continuous (Taylor.first g)) (hr : Joint (Taylor.rem g))
    (β : ℝ) : Joint (difference D g β) :=
  ((Joint.const hf).add ((Joint.id N).mul hr)).cont.add (hg.cont.mul
    ((D.slope_joint β).cont.add ((continuous_fst.mul ((D.slope_joint β).cont.pow 2)).mul
      (ratioExp_cont.comp (D.increment_joint β).cont))))

lemma difference_eq (g : Mark N) (β t : ℝ) (F : Space N) :
    g t F * Real.exp (D.increment β t F) = g 0 F + t*difference D g β t F := by
  rw [ratioExp_eq,difference,D.factor]
  linear_combination Taylor.exact_eq g t F

lemma relative_limit (hc : IsCutoff c) (β : ℝ) : Tendsto (D.relative β) (𝓝 0) (𝓝 1) := by
  have h : Joint (fun t F => D.q t F * Real.exp (D.increment β t F)) :=
    D.cutoff.cont.mul (Real.continuous_exp.comp (D.increment_joint β).cont)
  have ht := (Expansion.continuous_mean h β c).tendsto 0
  simp only [D.initial,Expansion.increment,Phase.zero,mul_zero,Real.exp_zero,mul_one,
    Laplace.pre_mean β hc] at ht
  exact ht

theorem fixed (hc : IsCutoff c) (hg : Joint g) (hf : Continuous (Taylor.first g))
    (hr : Joint (Taylor.rem g)) (hz : Balanced (g 0)) (β : ℝ) :
    Tendsto (fun t => ratio D g β t / t) (𝓝[≠] 0) (𝓝 (mean β c (difference D g β 0))) := by
  have h := difference_joint D hg hf hr β
  have ht := ((Expansion.continuous_mean h β c).tendsto 0).div
    (relative_limit D hc β) one_ne_zero
  rw [div_one] at ht
  apply (ht.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn : t ≠ 0 := ht
  have hw : Continuous (fun F => t * difference D g β t F) := continuous_const.mul (h.slice t)
  simp only [ratio,difference_eq,Laplace.add β c (hg.slice 0) hw,
    Model.cancelled β c (hg.slice 0) hz,zero_add,Laplace.scale_mean]
  rw [mul_div_assoc,mul_div_cancel_left₀ _ hn]
  rfl

end Insertion

end ChargeLimit.Thermal
