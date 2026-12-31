import ChargeLimit.WardFourier
import ChargeLimit.WardMixed

/-! The cut-off vector is the ordinary divergence applied to
a single test, including when the coefficients are complex. -/
noncomputable section
open Paper Filter Set MeasureTheory Complex
open scoped SchwartzMap Topology ContDiff InnerProductSpace
namespace ChargeLimit.LatticeWard
open Ordered
open Physical (partialTest)
variable {T : QuantumTheory} {L : Regulators} {k : ℕ}
open Physical (kin vacuum divCurrent partial_eq partial_compact TestFamily conserved)
open Tubes
variable {D : Data} {a b : Paper.Field} {f g : Test} {z y : ℂ} {α : Fin 4} {t : ℝ}

def carrier (T : QuantumTheory) (z y : ℂ) (α : Fin 4) (f : Test) : Physical.Op T :=
  Complex.I • divCurrent T z y α f

lemma carrier_expand (W : IsWightman T) (z y : ℂ) (α : Fin 4) (t : ℝ) (n : ℕ)
    (hg : HasCompactSupport (⇑g)) :
    carrier T z y α (wave t n hg) =
      ∑ μ, ∑ b, mark z y μ α b • T.field b (wave t n (partial_compact hg μ)) := by
  simp only [carrier,divCurrent,Physical.Frames.expand,Finset.smul_sum,smul_smul]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun b _ => ?_
  have he (c : ℂ) (q : Test) : T.field b (c • q) = c • T.field b q :=
    map_smul (Physical.testLinear (kin W) b) c q
  rw [← shifted_derivative,he,smul_smul,mark,lorentzRows,mul_comm (time μ)]

def currentVector (W : IsWightman T) (z y : ℂ) (α : Fin 4) (t : ℝ) (n : ℕ)
    (hg : HasCompactSupport (⇑g)) : T.domain :=
  carrier T z y α (wave t n hg) (vacuum (kin W))

theorem mixed_limit (W : IsWightman T) (z y : ℂ) (α : Fin 4) (a : Paper.Field)
    (hf : Late t f) (hg : Early t g) :
    Tendsto (fun n => ⟪T.vacuum,(T.field a (wave t n hf.1)
      (currentVector W z y α t n hg.1) : T.H)⟫_ℂ)
      atTop (𝓝 (mixed (sector T) z y α a f g)) := by
  simp only [currentVector,carrier_expand W,LinearMap.sum_apply,LinearMap.smul_apply,
    map_sum,map_smul,Submodule.coe_sum,Submodule.coe_smul,inner_sum,inner_smul_right,mixed]
  exact tendsto_finsetSum _ fun μ _ => tendsto_finsetSum _ fun b _ =>
    (centered W a b (before hf (hg.diff μ)) t).const_mul _

theorem mixed_zero (W : IsWightman T) (hc : conserved T z y) (α : Fin 4)
    (a : Paper.Field) (hf : Late t f) (hg : Early t g) :
    mixed (sector T) z y α a f g = 0 := by
  refine tendsto_nhds_unique (mixed_limit W z y α a hf hg) ?_
  have he (q : Test) : divCurrent T z y α q = 0 := hc α q _ (partial_eq q)
  simp only [currentVector,carrier,he,smul_zero,LinearMap.zero_apply,map_zero,
    Submodule.coe_zero,inner_zero_right]
  exact tendsto_const_nhds

end ChargeLimit.LatticeWard
