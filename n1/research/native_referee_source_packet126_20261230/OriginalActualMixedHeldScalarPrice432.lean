import OriginalActualMixedHeldScalar432
import OriginalActualHeldScorePrice432
import OriginalActualMixedPhysicalRowsFixedOrder432
import Mathlib.Tactic
/-! Deterministic quadratic and trace price of exactly the same
selected held mixed score. The three-factor derivative is a nested
ordered split; the cross estimate uses the two genuine RC caps. -/
noncomputable section
open Matrix
open scoped BigOperators
namespace XuGap.OriginalActualMixedHeldScalarPrice432
open OriginalActualMixedPhysicalRows432 OriginalActualMixedPhysicalRowsBudget432
 OriginalActualMixedPhysicalRowsFixedOrder432 OriginalActualMixedProducts432
 OriginalActualMixedHeldScalar432 OriginalActualHeldScorePrice432
variable {M:Type*}{I:Type}[Fintype I]

theorem mixedTrace_eq (Q C:List M→Matrix I I ℝ)(l:List M):
    Matrix.trace (mixedMatProd Q C l)=
      splitSum (fun p q=>Matrix.trace (Q p*C q)) (splitMarks l):=by
  simp only [Matrix.trace,Matrix.diag_apply,mixedMatProd,sum_splitSum]

theorem mixedQform_eq (Q:List M→Matrix I I ℝ)(Z:List M→I→ℝ)(l:List M):
    mixedQform Q Z l=splitSum (fun p q=>splitSum (fun u v=>cross (Q u) (Z p) (Z v)) (splitMarks q)) (splitMarks l):=by
  unfold mixedQform mixedDot mixedMatVec
  rw [sum_splitSum]
  unfold splitSum
  congr 1
  apply List.map_congr_left
  intro p _
  change (∑ i:I,Z p.1 i*splitSum (fun u v=>(Q u*ᵥZ v) i) (splitMarks p.2))=_
  calc
    _ = ∑ i:I,splitSum (fun u v=>Z p.1 i * (Q u*ᵥZ v) i) (splitMarks p.2) := by
      apply Finset.sum_congr rfl
      intro i _
      exact (splitSum_scale _ _ _).symm
    _ = splitSum (fun u v=>∑ i:I,Z p.1 i*(Q u*ᵥZ v) i) (splitMarks p.2) := sum_splitSum _ _
    _ = _ := by
      unfold splitSum
      congr 1
      apply List.map_congr_left
      intro q _
      change (∑ i:I, Z p.1 i*(Q q.1*ᵥ Z q.2) i) = cross (Q q.1) (Z p.1) (Z q.2)
      unfold cross
      apply Finset.sum_congr rfl
      intro i _
      change Z p.1 i * (∑j:I,(Q q.1) i j * Z q.2 j) = ∑j:I, Z p.1 i*(Q q.1) i j* Z q.2 j
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring

theorem actual_mixed_trace_price (Q C:List M→Matrix I I ℝ)(l:List M)(K D:ℝ)
    (hQ:∀p,p.length≤l.length→RC (Q p) K)
    (hC:∀p,p.length≤l.length→RC (C p) D):
    |Matrix.trace (mixedMatProd Q C l)|≤(2:ℝ)^l.length*((Fintype.card I:ℝ)*K*D):=by
  rw [mixedTrace_eq]
  apply (splitSum_abs _ _).trans
  rw [←splitSum_const l ((Fintype.card I:ℝ)*K*D)]
  apply splitSum_mono
  intro p hp
  have hlen:p.1.length+p.2.length=l.length:=by simpa using (splitMarks_order l p hp).length_eq
  exact trace_price (hQ p.1 (by omega)) (hC p.2 (by omega))

theorem actual_mixed_quadratic_price (Q:List M→Matrix I I ℝ)(Z:List M→I→ℝ)
    (l:List M)(K V:ℝ)(z:I→ℝ)
    (hQ:∀p,p.length≤l.length→RC (Q p) K)(hV:0≤V)
    (hZ:∀p,p.length≤l.length→energy (Z p)≤V*(1+energy z)):
    |mixedQform Q Z l|≤(2:ℝ)^l.length*((2:ℝ)^l.length*K*V*(1+energy z)):=by
  have hK:0≤K:=(hQ [] (by simp)).nonneg
  have hz:0≤energy z:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  let B:=K*V*(1+energy z)
  have hB:0≤B:=by dsimp [B];positivity
  rw [mixedQform_eq]
  apply (splitSum_abs _ _).trans
  rw [←splitSum_const l ((2:ℝ)^l.length*K*V*(1+energy z))]
  apply splitSum_mono
  intro p hp
  have hlen:p.1.length+p.2.length=l.length:=by simpa using (splitMarks_order l p hp).length_eq
  calc
    _≤splitSum (fun u v=>|cross (Q u) (Z p.1) (Z v)|) (splitMarks p.2):=splitSum_abs _ _
    _≤splitSum (fun _ _=>B) (splitMarks p.2):=by
      apply splitSum_mono
      intro q hq
      have hlen':q.1.length+q.2.length=p.2.length:=by simpa using (splitMarks_order p.2 q hq).length_eq
      have hc:=cross_price (hQ q.1 (by omega)) (Z p.1) (Z q.2)
      apply hc.trans
      dsimp [B]
      calc
        _≤K/2*(V*(1+energy z)+V*(1+energy z)):=mul_le_mul_of_nonneg_left (add_le_add
          (hZ p.1 (by omega)) (hZ q.2 (by omega))) (by positivity)
        _=_:=by ring
    _=(2:ℝ)^p.2.length*B:=splitSum_const p.2 B
    _≤(2:ℝ)^l.length*B:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hB
    _=_:=by dsimp [B];ring
end XuGap.OriginalActualMixedHeldScalarPrice432
#print axioms XuGap.OriginalActualMixedHeldScalarPrice432.mixedTrace_eq
#print axioms XuGap.OriginalActualMixedHeldScalarPrice432.mixedQform_eq
#print axioms XuGap.OriginalActualMixedHeldScalarPrice432.actual_mixed_trace_price
#print axioms XuGap.OriginalActualMixedHeldScalarPrice432.actual_mixed_quadratic_price
