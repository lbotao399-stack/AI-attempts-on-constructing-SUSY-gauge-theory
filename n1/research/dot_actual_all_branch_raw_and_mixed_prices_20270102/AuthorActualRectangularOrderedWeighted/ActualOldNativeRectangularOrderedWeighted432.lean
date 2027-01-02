import ActualOldNativeRectangularOrderedProduct432
import Mathlib.Analysis.Complex.Exponential
/-! Original ordered rectangular product with the actual one-root
normalization. The internal intermediate root is transferred only
once using the source row's polynomial moment; exponential weights
follow the real physical triangle inequality. -/
noncomputable section
namespace XuGap.OriginalActualMixedPhysicalRows432
open OriginalActualMixedPhysicalRowsBudget432
open scoped BigOperators
variable {M R S T:Type*} [Fintype R][Fintype S][Fintype T]

def actualRectangularNormalized432 {I J:Type*}(A:List M→I→J→ℝ)
    (d:I→J→ℝ)(ρ:ℝ)(τ:I→ℝ)(p:List M)(i:I)(j:J):ℝ:=
  (|A p i j|/(τ i)^p.length)*Real.exp (ρ*d i j)

theorem actualRectangularNormalizedNonneg432 {I J:Type*}(A:List M→I→J→ℝ)
    (d:I→J→ℝ)(ρ:ℝ)(τ:I→ℝ)(hτ:∀i,0<τ i)(p:List M)(i:I)(j:J):
    0≤actualRectangularNormalized432 A d ρ τ p i j:=
  mul_nonneg (div_nonneg (abs_nonneg _) (pow_nonneg (hτ i).le _)) (Real.exp_nonneg _)

theorem actualRectangularOrderedWeightedPoint432
    (A:List M→R→S→ℝ)(B:List M→S→T→ℝ)
    (dA:R→S→ℝ)(dB:S→T→ℝ)(dC:R→T→ℝ)(ρ:ℝ)
    (τ:R→ℝ)(σ:S→ℝ)(hτ:∀i,0<τ i)(hσ:∀s,0<σ s)
    (l:List M)(μ:R→S→ℝ)(hρ:0≤ρ)
    (htri:∀i s j,dC i j≤dA i s+dB s j)
    (hμ:∀i s,0≤μ i s)
    (htransfer:∀q:List M,q.length≤l.length→∀i s,σ s^q.length≤τ i^q.length*μ i s)
    (i:R)(j:T):
    actualRectangularNormalized432 (actualRectangularMixedProduct432 A B) dC ρ τ l i j≤
      splitSum (fun p q=>∑s:S,
        μ i s*actualRectangularNormalized432 A dA ρ τ p i s*
          actualRectangularNormalized432 B dB ρ σ q s j) (splitMarks l):=by
  let NA:=actualRectangularNormalized432 A dA ρ τ
  let NB:=actualRectangularNormalized432 B dB ρ σ
  have hp(p q:List M)(hp:(p,q)∈splitMarks l)(s:S):
      |A p i s*B q s j|/τ i^l.length*Real.exp (ρ*dC i j)≤μ i s*NA p i s*NB q s j:=by
    have hlen:= (splitMarks_order l (p,q) hp).length_eq
    simp only [List.length_append] at hlen
    have hq:q.length≤l.length:=by omega
    have hX:0<τ i^p.length:=pow_pos (hτ i) _
    have hY:0<τ i^q.length:=pow_pos (hτ i) _
    have hZ:0<σ s^q.length:=pow_pos (hσ s) _
    have hW:τ i^l.length=τ i^p.length*τ i^q.length:=by rw [←pow_add,hlen]
    have hs:|B q s j|/τ i^q.length≤μ i s*(|B q s j|/σ s^q.length):=by
      apply (div_le_iff₀ hY).2
      have h:=mul_le_mul_of_nonneg_left (htransfer q hq i s)
        (div_nonneg (abs_nonneg (B q s j)) hZ.le)
      rw [div_mul_cancel₀ _ hZ.ne'] at h
      exact h.trans_eq (by ring)
    have he:Real.exp (ρ*dC i j)≤Real.exp (ρ*dA i s)*Real.exp (ρ*dB s j):=by
      rw [←Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left (htri i s j) hρ])
    rw [abs_mul,hW,mul_div_mul_comm]
    calc
      _≤(|A p i s|/τ i^p.length*(μ i s*(|B q s j|/σ s^q.length)))*
          (Real.exp (ρ*dA i s)*Real.exp (ρ*dB s j)):=by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hs (div_nonneg (abs_nonneg _) hX.le)) he
          (Real.exp_nonneg _)
        exact mul_nonneg (div_nonneg (abs_nonneg _) hX.le)
          (mul_nonneg (hμ i s) (div_nonneg (abs_nonneg _) hZ.le))
      _=_:=by unfold NA NB actualRectangularNormalized432;ring
  unfold actualRectangularNormalized432 actualRectangularMixedProduct432
  let S0:=splitMarks l
  let c:=Real.exp (ρ*dC i j)/τ i^l.length
  have hc:0≤c:=div_nonneg (Real.exp_nonneg _) (pow_nonneg (hτ i).le _)
  calc
    _=c*|splitSum (fun p q=>∑s:S,A p i s*B q s j) S0|:=by unfold c;ring
    _≤c*splitSum (fun p q=>|∑s:S,A p i s*B q s j|) S0:=
      mul_le_mul_of_nonneg_left (splitSum_abs _ _) hc
    _=splitSum (fun p q=>c*|∑s:S,A p i s*B q s j|) S0:= (splitSum_scale _ _ _).symm
    _≤splitSum (fun p q=>∑s:S,μ i s*NA p i s*NB q s j) S0:=by
      apply splitSum_mono
      intro r hr
      calc
        _≤c*∑s:S,|A r.1 i s*B r.2 s j|:=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hc
        _=∑s:S,|A r.1 i s*B r.2 s j|/τ i^l.length*Real.exp (ρ*dC i j):=by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro s _
          unfold c;ring
        _≤_:=Finset.sum_le_sum (fun s _=>hp r.1 r.2 hr s)

theorem actualRectangularOrderedWeightedRows432
    (A:List M→R→S→ℝ)(B:List M→S→T→ℝ)
    (dA:R→S→ℝ)(dB:S→T→ℝ)(dC:R→T→ℝ)(ρ:ℝ)
    (τ:R→ℝ)(σ:S→ℝ)(hτ:∀i,0<τ i)(hσ:∀s,0<σ s)
    (l:List M)(μ:R→S→ℝ)(hρ:0≤ρ)
    (htri:∀i s j,dC i j≤dA i s+dB s j)
    (hμ:∀i s,0≤μ i s)
    (htransfer:∀q:List M,q.length≤l.length→∀i s,σ s^q.length≤τ i^q.length*μ i s)
    (Ar Ac Br Bc:List M→ℝ)(hBr:∀p,0≤Br p)(hAc:∀p,0≤Ac p)
    (hArb:∀p i,∑s:S,μ i s*actualRectangularNormalized432 A dA ρ τ p i s≤Ar p)
    (hAcb:∀p s,∑i:R,μ i s*actualRectangularNormalized432 A dA ρ τ p i s≤Ac p)
    (hBrb:∀p s,∑j:T,actualRectangularNormalized432 B dB ρ σ p s j≤Br p)
    (hBcb:∀p j,∑s:S,actualRectangularNormalized432 B dB ρ σ p s j≤Bc p):
    (∀i:R,∑j:T,actualRectangularNormalized432 (actualRectangularMixedProduct432 A B) dC ρ τ l i j≤
       splitSum (fun p q=>Ar p*Br q) (splitMarks l))∧
    (∀j:T,∑i:R,actualRectangularNormalized432 (actualRectangularMixedProduct432 A B) dC ρ τ l i j≤
       splitSum (fun p q=>Ac p*Bc q) (splitMarks l)):=by
  let NA:=actualRectangularNormalized432 A dA ρ τ
  let NB:=actualRectangularNormalized432 B dB ρ σ
  let C:=actualRectangularNormalized432 (actualRectangularMixedProduct432 A B) dC ρ τ l
  have hNA:∀p i s,0≤NA p i s:=actualRectangularNormalizedNonneg432 A dA ρ τ hτ
  have hNB:∀p s j,0≤NB p s j:=actualRectangularNormalizedNonneg432 B dB ρ σ hσ
  have hC:=actualRectangularOrderedWeightedPoint432 A B dA dB dC ρ τ σ hτ hσ l μ hρ htri hμ htransfer
  constructor
  · intro i
    calc
      _≤∑j:T,splitSum (fun p q=>∑s:S,μ i s*NA p i s*NB q s j) (splitMarks l):=
        Finset.sum_le_sum (fun j _=>hC i j)
      _=splitSum (fun p q=>∑s:S,μ i s*NA p i s*(∑j:T,NB q s j)) (splitMarks l):=by
        rw [sum_splitSum]
        unfold splitSum
        congr 1
        apply List.map_congr_left
        intro p _
        dsimp only
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _≤_:=by
        apply splitSum_mono
        intro p _
        calc
          _≤∑s:S,μ i s*NA p.1 i s*Br p.2:=Finset.sum_le_sum (fun s _=>
            mul_le_mul_of_nonneg_left (hBrb p.2 s) (mul_nonneg (hμ i s) (hNA p.1 i s)))
          _=(∑s:S,μ i s*NA p.1 i s)*Br p.2:=by rw [Finset.sum_mul]
          _≤_:=mul_le_mul_of_nonneg_right (hArb p.1 i)
            (hBr p.2)
  · intro j
    calc
      _≤∑i:R,splitSum (fun p q=>∑s:S,μ i s*NA p i s*NB q s j) (splitMarks l):=
        Finset.sum_le_sum (fun i _=>hC i j)
      _=splitSum (fun p q=>∑s:S,(∑i:R,μ i s*NA p i s)*NB q s j) (splitMarks l):=by
        rw [sum_splitSum]
        unfold splitSum
        congr 1
        apply List.map_congr_left
        intro p _
        dsimp only
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
      _≤_:=by
        apply splitSum_mono
        intro p _
        calc
          _≤∑s:S,Ac p.1*NB p.2 s j:=Finset.sum_le_sum (fun s _=>
            mul_le_mul_of_nonneg_right (hAcb p.1 s) (hNB p.2 s j))
          _=Ac p.1*(∑s:S,NB p.2 s j):=by rw [Finset.mul_sum]
          _≤_:=mul_le_mul_of_nonneg_left (hBcb p.2 j) (hAc p.1)
end XuGap.OriginalActualMixedPhysicalRows432
#print axioms XuGap.OriginalActualMixedPhysicalRows432.actualRectangularOrderedWeightedPoint432
#print axioms XuGap.OriginalActualMixedPhysicalRows432.actualRectangularOrderedWeightedRows432
