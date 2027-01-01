import ActualOldOrdinaryFineShiftCarry432
import ActualOldOrdinaryFineCellL2Price432
/-! Both-end contraction over the true fine residue and spin roster.
For physical displacement u the actual coarse carry depends on r;
partition into its sixteen exact floor/ceil choices, then use Cauchy
on each fiber and the true shift equivalence. No independent
translation of the common fine endpoint. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
set_option maxHeartbeats 1000000

def actualOldOrdinarySpinShiftEquiv432(L:ℕ)(hL:0<L)(u:Fin 4→ℤ):
    ActualOldOrdinaryFineCell432 L≃ActualOldOrdinaryFineCell432 L:=
  Equiv.prodCongr (actualOldOrdinaryFineShiftEquiv432 L hL u) (Equiv.refl _)

def actualOldOrdinaryCarryFromChoice432(L:ℕ)(u:Fin 4→ℤ)(b:Fin 4→Bool):Fin 4→ℤ:=
  fun i=>u i/(L:ℤ)+(if b i then 1 else 0)

theorem actualOldOrdinaryShiftedEndCellCauchy432(L:ℕ)(hL:0<L)(u d:Fin 4→ℤ)
    (f:ActualOldOrdinaryFineCell432 L→ℂ)
    (g:(Fin 4→ℤ)→ActualOldOrdinaryFineCell432 L→ℂ):
    (∑r:ActualOldOrdinaryFineCell432 L,‖f r‖*
      ‖g (d+actualOldOrdinaryFineShiftCarry432 L r.1 u)
        (actualOldOrdinarySpinShiftEquiv432 L hL u r)‖)≤
      ∑b:Fin 4→Bool,Real.sqrt (∑r:ActualOldOrdinaryFineCell432 L,‖f r‖^2)*
        Real.sqrt (∑r:ActualOldOrdinaryFineCell432 L,
          ‖g (d+actualOldOrdinaryCarryFromChoice432 L u b) r‖^2):=by
  classical
  let e:=actualOldOrdinarySpinShiftEquiv432 L hL u
  let b:=fun (r:ActualOldOrdinaryFineCell432 L)=>actualOldOrdinaryFineShiftCarryChoice432 L r.1 u
  have hc(r:ActualOldOrdinaryFineCell432 L):
      actualOldOrdinaryFineShiftCarry432 L r.1 u=actualOldOrdinaryCarryFromChoice432 L u (b r):=by
    funext i;exact actualOldOrdinaryFineShiftCarryChoiceExact432 L hL r.1 u i
  simp_rw [hc]
  calc
    _=∑c:Fin 4→Bool,∑r:ActualOldOrdinaryFineCell432 L,
        if b r=c then ‖f r‖*‖g (d+actualOldOrdinaryCarryFromChoice432 L u c) (e r)‖ else 0:=by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl;intro r _
      rw [Finset.sum_eq_single (b r)]
      · simp [e]
      · intro c _ h;simp [Ne.symm h]
      · simp
    _≤∑c:Fin 4→Bool,∑r:ActualOldOrdinaryFineCell432 L,
      ‖f r‖*‖g (d+actualOldOrdinaryCarryFromChoice432 L u c) (e r)‖:=by
      apply Finset.sum_le_sum;intro c _
      apply Finset.sum_le_sum;intro r _
      split_ifs
      · exact le_rfl
      · positivity
    _≤_:=by
      apply Finset.sum_le_sum;intro c _
      have h:=Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun r=>‖f r‖)
        (fun r=>‖g (d+actualOldOrdinaryCarryFromChoice432 L u c) (e r)‖)
      rw [Equiv.sum_comp e (fun r=>‖g (d+actualOldOrdinaryCarryFromChoice432 L u c) r‖^2)] at h
      exact h

theorem actualOldOrdinaryShiftedEndCellScale432(L:ℕ)(hL:0<L)(u d:Fin 4→ℤ)(ν₁ ν₂:ℕ)
    (f:ActualOldOrdinaryFineCell432 L→ℂ)(g:(Fin 4→ℤ)→ActualOldOrdinaryFineCell432 L→ℂ)
    (C₁:ℝ)(C₂:(Fin 4→ℤ)→ℝ)(hC₁:0≤C₁)(hC₂:∀q,0≤C₂ q)
    (hF:Real.sqrt (∑r:ActualOldOrdinaryFineCell432 L,‖f r‖^2)≤C₁*Real.sqrt L/(L:ℝ)^ν₁)
    (hG:∀q,Real.sqrt (∑r:ActualOldOrdinaryFineCell432 L,‖g q r‖^2)≤C₂ q*Real.sqrt L/(L:ℝ)^ν₂):
    (∑r:ActualOldOrdinaryFineCell432 L,‖f r‖*
      ‖g (d+actualOldOrdinaryFineShiftCarry432 L r.1 u)
        (actualOldOrdinarySpinShiftEquiv432 L hL u r)‖)≤
      C₁*(∑b:Fin 4→Bool,C₂ (d+actualOldOrdinaryCarryFromChoice432 L u b))*(L:ℝ)/(L:ℝ)^(ν₁+ν₂):=by
  have hLr:0<(L:ℝ):=by exact_mod_cast hL
  apply (actualOldOrdinaryShiftedEndCellCauchy432 L hL u d f g).trans
  calc
    _≤∑b:Fin 4→Bool,(C₁*Real.sqrt L/(L:ℝ)^ν₁)*
      (C₂ (d+actualOldOrdinaryCarryFromChoice432 L u b)*Real.sqrt L/(L:ℝ)^ν₂):=by
      apply Finset.sum_le_sum;intro b _
      exact mul_le_mul hF (hG _) (Real.sqrt_nonneg _) (by positivity)
    _=_:=by
      simp_rw [show ∀b:Fin 4→Bool,(C₁*Real.sqrt L/(L:ℝ)^ν₁)*
        (C₂ (d+actualOldOrdinaryCarryFromChoice432 L u b)*Real.sqrt L/(L:ℝ)^ν₂)=
        (C₁*(L:ℝ)/(L:ℝ)^(ν₁+ν₂))*C₂ (d+actualOldOrdinaryCarryFromChoice432 L u b) by
          intro b;rw [pow_add];field_simp [hLr.ne'];rw [Real.sq_sqrt hLr.le] <;> ring,
        ←Finset.mul_sum]
      ring
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryShiftedEndCellCauchy432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryShiftedEndCellScale432
