import ActualOldNativeInputUnretainedCarry432
import ActualOldNativeSameCutWeightedRow432

/-! Original (10.8) coarse carry and bounded rough defect at actual
physical rows. Direct component is clamped by the actual whole
coarse chord; secondary is zero unless true relaxed retained test,
then exact weighted absolute transported row gives the bound.
A genuine rough defect absolute row bound therefore costs only
three times H times the squared carry bound per coarse face. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualSixPhysicalRows851 XuGap.ActualPhysicalRowsBuild851
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualPhysicalRowPriceBinding851
open scoped Matrix BigOperators
variable {F B C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K]
  [DecidableEq F][DecidableEq C]
variable {n m:ℕ}[NeZero n][NeZero m]

theorem actualOldNativeInputCarryAllAbs432
    (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
    (H:ℝ)(hH:0≤H)(ht:0≤X.tc)
    (hRow:∀q:C,∀a:Fin 3,∑p:C×Fin 3,|X.ellc (q,a) p| * Real.exp (X.dc q p.1/X.rsel)≤H)
    (q:CC C):|carry X.eval q|≤(Real.sqrt X.cdc+H)*X.tc:=by
  classical
  by_cases hq:q.2.1=0
  · have h:|carry X.eval (q.1,0,q.2.2)|≤Real.sqrt X.cdc*X.tc:=
      actualOldNativeInputCarryFirstAbs432 X ht q.1 q.2.2
    have he:(q.1,0,q.2.2)=q:=by rcases q with ⟨q,i,b⟩;simp_all
    rw [he] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) ht)
  · by_cases hm:X.eval.maskc q.1=true
    · have hmask:retained X.tc X.rsel X.dc (fun p:C=>chord (X.coarseGroup p)) q.1=true:=hm
      have hb:=retainedCurvatureRow X.tc X.rsel H ht X.coarseGroup X.dc X.ellc q.1 q.2.2 hmask (hRow q.1 q.2.2)
      have he:carry X.eval q=(X.ellc*ᵥfun p:C×Fin 3=>curvature (X.coarseGroup p.1) p.2) (q.1,q.2.2):=by
        unfold carry coarseCarry
        rw [if_neg hq,if_pos hm]
        change (if q.2.1=0 then _ else _)=_
        rw [if_neg hq]
        rfl
      rw [he]
      exact hb.trans (by nlinarith [mul_nonneg (Real.sqrt_nonneg X.cdc) ht])
    · have hf:X.eval.maskc q.1=false:=by cases h:X.eval.maskc q.1 <;> simp_all
      have he:carry X.eval q=0:=by unfold carry coarseCarry;rw [if_neg hq,hf];rfl
      rw [he,abs_zero]
      positivity

theorem actualOldNativeInputDefectBoundFromCarry432
    (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
    (H B0:ℝ)(hH:0≤H)(hB:0≤B0)
    (hCarry:∀q:CC C,|carry X.eval q|≤B0)
    (q:C)(hDef:∀i:Fin 2,∀a:Fin 3,∑p:CC C,|defectMatrix X.eval (q,i,a) p|≤H):
    |defectEnergy X.eval q|≤3*H*B0^2:=by
  have hOne(i:Fin 2)(a:Fin 3):
      |((defectMatrix X.eval)*ᵥcarry X.eval) (q,i,a)|≤H*B0:=by
    change |∑p:CC C,defectMatrix X.eval (q,i,a) p*carry X.eval p|≤_
    calc
      _≤∑p:CC C,|defectMatrix X.eval (q,i,a) p*carry X.eval p|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑p:CC C,|defectMatrix X.eval (q,i,a) p| * B0:=Finset.sum_le_sum (fun p _=>by
        rw [abs_mul];exact mul_le_mul_of_nonneg_left (hCarry p) (abs_nonneg _))
      _≤_:=by rw [←Finset.sum_mul];exact mul_le_mul_of_nonneg_right (hDef i a) hB
  unfold defectEnergy
  rw [abs_div,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
  apply (div_le_iff₀ (by norm_num:0<(2:ℝ))).mpr
  calc
    _≤∑i:Fin 2,|∑a:Fin 3,carry X.eval (q,i,a)*
      ((defectMatrix X.eval)*ᵥcarry X.eval) (q,i,a)|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑i:Fin 2,∑a:Fin 3,|carry X.eval (q,i,a)*((defectMatrix X.eval)*ᵥcarry X.eval) (q,i,a)|:=
      Finset.sum_le_sum (fun i _=>Finset.abs_sum_le_sum_abs _ _)
    _≤∑i:Fin 2,∑a:Fin 3,B0*(H*B0):=Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun a _=>by
      rw [abs_mul];exact mul_le_mul (hCarry _) (hOne i a) (abs_nonneg _) hB))
    _=_:=by simp;ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeInputCarryAllAbs432
#print axioms Step17Source.Occupied.Marked.actualOldNativeInputDefectBoundFromCarry432
