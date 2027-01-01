import ActualOldBuildSameLevelFlowFieldsTurn432
import LevelFlow.Basis
import WeightTurn.Bound

/-! Literal actual fixed reference coefficient cost of native
LevelFlow emit. Choose the same actual fixed stamp across active
lattices. A finite coordinate bound on the genuine computed
Rows (from actual Short and Columns path) yields original hCost.
No separate fitted map or inverse is introduced. -/
noncomputable section
open scoped BigOperators
open Filter Topology Set
open LatticeGap LatticeCharacter WeightTurn
namespace LevelFlow

def actualOldLevelFlowCoeffCurrency432(J:Label→ₗ[ℂ]Raw)(d:ℕ)(l:List Factor):ℝ:=
  ∑j:Index Unit d,∑k:Fin (size (field j)),
    ‖coeff l (J (takeLabel (field j) (Module.finBasis ℂ (Field (field j)) k)))‖

theorem actualOldLevelFlowEmitCoeffBound432(J:Label→ₗ[ℂ]Raw)
    (d:ℕ)(x:Rows Field Unit d)(A:ℝ)(hA:0≤A)
    (hRows:∀j:Index Unit d,∀k:Fin (size (field j)),
      ‖(Module.finBasis ℂ (Field (field j))).repr (x j) k‖≤A)
    (γ:List (Fin 4))(l:List Factor):
    ‖coeff l (emit J d x γ)‖≤A*actualOldLevelFlowCoeffCurrency432 J d l:=by
  rw [emit_at]
  change ‖coeffL l (∑j:Index Unit d,if γ=directions j then J (takeLabel (field j) (x j)) else 0)‖≤_
  rw [map_sum]
  unfold actualOldLevelFlowCoeffCurrency432
  rw [Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  by_cases h:γ=directions j
  · rw [if_pos h,←(Module.finBasis ℂ (Field (field j))).sum_repr (x j)]
    simp only [map_sum,map_smul,smul_eq_mul]
    rw [Finset.mul_sum]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro k hk
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hRows j k) (norm_nonneg _)
  · rw [if_neg h,map_zero,norm_zero]
    positivity

variable {tr:Trajectory}(s:Region)(C:∀d i N,s d i N→Chart d)
variable (J:Label→ₗ[ℂ]Raw)
variable (hGood:∀d i N,∀h:s d i N,(C d i N h).good)

theorem actualOldLevelFlowChartCoeffCost432
    (hStamp:∀d i N,∀h:s d i N,(C d i N h).stamp=J)
    (hCoord:∀d v,PureWeight d v→∃A:ℝ,0≤A∧∀i N,∀h:s d i N,
      ∀j:Index Unit d,∀k:Fin (size (field j)),
        ‖(Module.finBasis ℂ (Field (field j))).repr ((C d i N h).coefficients v j) k‖≤A):
    ∀d v,PureWeight d v→∀γ l,∀ε>0,∃D:ℝ,∀i N,∀h:s d i N,
      ‖coeff l ((C d i N h).column v γ)‖≤
        D*tr.a N^(-ε-((d:ℝ)-2*γ.length-wordWeight l)/2):=by
  intro d v hv γ l ε he
  obtain ⟨A,hA,hRows⟩:=hCoord d v hv
  let K:=A*actualOldLevelFlowCoeffCurrency432 J d l
  have hK:0≤K:=by unfold K actualOldLevelFlowCoeffCurrency432;positivity
  have hAbs:∀i N,∀h:s d i N,‖coeff l ((C d i N h).column v γ)‖≤K:=by
    intro i N h
    change ‖coeff l (emit (C d i N h).stamp d ((C d i N h).coefficients v) γ)‖≤K
    rw [hStamp]
    exact actualOldLevelFlowEmitCoeffBound432 J d _ A hA (hRows i N h) γ l
  by_cases hg:2*γ.length≤d
  · by_cases hl:wordWeight l≤d-2*γ.length
    · let p:ℝ:=ε+((d:ℝ)-2*γ.length-wordWeight l)/2
      have hp:0≤p:=by
        have hh:2*γ.length+wordWeight l≤d:=by omega
        have hh':(2:ℝ)*γ.length+wordWeight l≤d:=by exact_mod_cast hh
        unfold p
        linarith
      obtain ⟨R,hR⟩:=tr.a_lim.bddAbove_range
      have hr:0<R:=(tr.a_pos 0).trans_le (hR (Set.mem_range_self 0))
      refine ⟨K*R^p,fun i N h=>(hAbs i N h).trans ?_⟩
      rw [show -ε-((d:ℝ)-2*γ.length-wordWeight l)/2= -p by unfold p;ring,
        Real.rpow_neg (tr.a_pos N).le,←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos (tr.a_pos N) p)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (tr.a_pos N).le (hR (Set.mem_range_self N)) hp) hK
    · refine ⟨0,fun i N h=>?_⟩
      have hh:= (C d i N h).filtered (hGood d i N h) hv.mem γ
      have hz:coeff l ((C d i N h).column v γ)=0:=by
        by_contra hn
        exact hl (letter_bound hh.1 l hn)
      simp [hz]
  · refine ⟨0,fun i N h=>?_⟩
    have hz:(C d i N h).column v γ=0:=by
      change emit (C d i N h).stamp d ((C d i N h).coefficients v) γ=0
      rw [emit_at]
      apply Finset.sum_eq_zero
      intro j hj
      have hn:γ≠directions j:=by
        intro e
        apply hg
        rw [e]
        have hc:=LevelFlow.cost j
        omega
      simp [hn]
    simp [hz,coeffL]

end LevelFlow
