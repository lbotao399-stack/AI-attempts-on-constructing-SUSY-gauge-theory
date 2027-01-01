import ActualPaperOneWordTwoScaleError432
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! Packet181-shaped arithmetic receiver: birth loss L^(-(t-1-s)/20)
at fixed observing s, joint heat loss 2^(-(T(n)-t)) plus ρ^(2(T(n)-t)),
with heat constants depending on t but never n. The actual normalized
whole marked discrepancy and actual W validity at chosen t remain inputs. -/
namespace Paper
open Filter
open scoped Topology BigOperators
noncomputable section

theorem actualPaperPacket181GeometricWordRate432
    {I:Type*}[Fintype I](Θ:ℕ→Type*)(good:∀n,Θ n→Prop)
    (valid:ℕ→ℕ→Prop)
    (x:ℕ→I→ℂ)(y:∀t n:ℕ,Θ n→I→ℂ)
    (s:ℕ)(T:ℕ→ℕ)(hT:Tendsto T atTop atTop)
    (L ρ:ℝ)(hL:1<L)(hρ0:0≤ρ)(hρ1:ρ<1)
    (Cb:I→ℝ)(Ch Cρ:I→ℕ→ℝ)
    (hLarge:∀p,∀ᶠ t in atTop,∀ᶠ n in atTop,∀θ:Θ n,good n θ→
      ‖x n p-y t n θ p‖≤Cb p*(L^(-(1:ℝ)/20))^(t-(s+1))+
      (Ch p t*(1/2:ℝ)^(T n-t)+Cρ p t*(ρ^2)^(T n-t)))
    (hValid:∀ᶠ t in atTop,∀ᶠ n in atTop,valid t n):
    ∀ε:ℝ,0<ε→∃t:ℕ,∀ᶠ n in atTop,valid t n ∧
      ∀θ:Θ n,good n θ→∀p,‖x n p-y t n θ p‖≤ε:=by
  have hq0:0≤L^(-(1:ℝ)/20):=(Real.rpow_pos_of_pos (lt_trans zero_lt_one hL) _).le
  have hq1:L^(-(1:ℝ)/20)<1:=Real.rpow_lt_one_of_one_lt_of_neg hL (by norm_num)
  have hr2:ρ^2<1:=by nlinarith
  apply actualPaperOneWordTwoScaleError432 Θ good valid x y
    (fun p t=>Cb p*(L^(-(1:ℝ)/20))^(t-(s+1)))
    (fun p t n=>Ch p t*(1/2:ℝ)^(T n-t)+Cρ p t*(ρ^2)^(T n-t)) _ _ hLarge hValid
  · intro p
    have hh:=((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp
      (tendsto_sub_atTop_nat (s+1))).const_mul (Cb p)
    simpa using hh
  · intro p t
    have hs: Tendsto (fun n=>T n-t) atTop atTop:=(tendsto_sub_atTop_nat t).comp hT
    have h1:=((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2)
      (by norm_num : (1/2:ℝ)<1)).comp hs).const_mul (Ch p t)
    have h2:=((tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg ρ) hr2).comp hs).const_mul (Cρ p t)
    simpa using h1.add h2

end
end Paper
#print axioms Paper.actualPaperPacket181GeometricWordRate432
