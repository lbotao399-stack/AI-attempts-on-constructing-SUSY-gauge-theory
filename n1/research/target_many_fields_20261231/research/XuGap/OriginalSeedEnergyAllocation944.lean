import Mathlib.Tactic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-! November Lemma 10.3: all flags have an actual medium
coarse-row or very-large physical input witness. Count each
physical carrier once and allocate its reserved energy to at
most J assigned flags. No independent seed losses. -/
namespace XuGap
open scoped BigOperators
noncomputable section

theorem originalSeedWitnessCard944 {S P V:Type*} [Fintype S] [Fintype P] [Fintype V] [DecidableEq P] [DecidableEq V]
    (f:S→P⊕V) (J:ℕ)
    (h:∀ j: P⊕V, (Fintype.card { i:S // f i=j })≤J) :
    Fintype.card S≤J*(Fintype.card P+Fintype.card V) := by
  classical
  calc
    _=Fintype.card (Σ j:P⊕V,{i:S // f i=j}):=(Fintype.card_congr (Equiv.sigmaFiberEquiv f)).symm
    _=∑ j:P⊕V,Fintype.card {i:S // f i=j}:=Fintype.card_sigma
    _≤∑ _j:P⊕V,J:=Finset.sum_le_sum fun j _=>h j
    _=_:=by simp [Fintype.card_sum,mul_comm]

/-- Write m for all fine/noise seeds, h for those very large,
p for distinct medium coarse witness rows and q for output flags.
After the L then W0 choices the retained positive per-carrier
lower bounds are α t² for ordinary seeds, β t t_large for
very-large inputs and γ t² for medium rows. The first residual
loss is C r^4 t² per very-large input and the second δ t² per
actual typed seed. High inputs pay their own seed and all
assigned flags, with correct bounded incidence. -/
theorem originalSeedEnergyAllocation944 (m h p q J:ℕ)
    (hm:h≤m) (hq:q≤J*(p+h))
    (t T α β γ C δ c E:ℝ) (ht:0<t) (hc:0≤c)
    (ha:c≤α) (hg:c*(J:ℝ)≤γ)
    (hb:(c+C+c*(J:ℝ))*t≤β*T)
    (hE:α*t^2*((m:ℝ)-(h:ℝ))+β*t*T*(h:ℝ)+γ*t^2*(p:ℝ)-
      C*t^2*(h:ℝ)-δ*t^2*((m:ℝ)+(q:ℝ))≤E) :
    (c-δ)*t^2*((m:ℝ)+(q:ℝ))≤E:=by
  have hmh:0≤(m:ℝ)-(h:ℝ):=sub_nonneg.mpr (by exact_mod_cast hm)
  have hq':(q:ℝ)≤(J:ℝ)*((p:ℝ)+(h:ℝ)):=by exact_mod_cast hq
  have a:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (sq_nonneg t)) hmh
  have b:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb ht.le) (Nat.cast_nonneg h)
  have g:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg (sq_nonneg t)) (Nat.cast_nonneg p)
  have f:=mul_le_mul_of_nonneg_left hq' (mul_nonneg hc (sq_nonneg t))
  nlinarith only [a,b,g,f,hE]

#print axioms originalSeedWitnessCard944
#print axioms originalSeedEnergyAllocation944
end
end XuGap
