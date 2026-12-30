import ActualFineMarkGeometry
import RootedMarkRows

/-! Rooted localization of the literal changed coarse Wilson H from
one first-constituent fine-link variation. The volume-independent mark
budget is proportional to the actual operator difference, not simply
a bound on every matrix entry independently. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Step18Aux.LocalHeat.Mark
open Paper Matrix YM.CF
open scoped BigOperators Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
variable {N:ℕ+}

def HMarkConstant : ℝ := (12*3^4:ℝ)^2*Real.exp (2*localRate)

theorem HMarkConstant_nonneg : 0≤HMarkConstant := by unfold HMarkConstant; positivity

theorem H_change_root (cut:Paper.Lattice N) (U:GaugeField N) (e:Paper.Lattice N×Fin 4)
    (g:SU2) (hU:Regular U) (hV:Regular (Function.update U e g)) (a:Component N) (ha:a.1=e.1) :
    let Δ := actualH cut (Function.update U e g)-actualH cut U
    rootCost localRate a Δ≤HMarkConstant*‖Δ‖ := by
  dsimp only
  let V := Function.update U e g
  let Δ := actualH cut V-actualH cut U
  change rootCost localRate a Δ≤HMarkConstant*‖Δ‖
  have hrow : ∀ p q, 1<dist a p → Δ p q=0 := by
    intro p q hp
    simp [Δ,V,H_change_row_support cut U e g p q a ha hp]
  have hcol : ∀ p q, 1<dist a q → Δ p q=0 := by
    intro p q hq
    simp [Δ,V,H_change_col_support cut U e g p q a ha hq hU hV]
  have hw : ∀ p:Component N, dist a p≤1 → weight localRate a p≤Real.exp localRate := by
    intro p h
    unfold weight
    apply Real.exp_le_exp.mpr
    have he : (dist a p:ℝ)≤1 := by exact_mod_cast h
    simpa using mul_le_mul_of_nonneg_left he localRate_pos.le
  calc
    rootCost localRate a Δ≤∑ p:Component N,∑ q:Component N,
      if dist a p≤1 ∧ dist a q≤1 then Real.exp (2*localRate)*‖Δ‖ else 0 := by
      unfold rootCost
      apply Finset.sum_le_sum
      intro p _
      apply Finset.sum_le_sum
      intro q _
      by_cases hp:dist a p≤1
      · by_cases hq:dist a q≤1
        · rw [if_pos ⟨hp,hq⟩,show 2*localRate=localRate+localRate by ring,Real.exp_add]
          exact mul_le_mul (mul_le_mul (hw p hp) (hw q hq) (weight_pos ..).le (Real.exp_nonneg _))
            (norm_entry _ _ _) (norm_nonneg _) (by positivity)
        · simp [hp,hq,hcol p q (lt_of_not_ge hq)]
      · simp [hp,hrow p q (lt_of_not_ge hp)]
    _=((ball a 1).card:ℝ)^2*Real.exp (2*localRate)*‖Δ‖ := by
      have he (p:Component N) :
          (∑ q:Component N,if dist a p≤1 ∧ dist a q≤1 then Real.exp (2*localRate)*‖Δ‖ else 0)=
          if dist a p≤1 then ((ball a 1).card:ℝ)*(Real.exp (2*localRate)*‖Δ‖) else 0 := by
        by_cases hp:dist a p≤1
        · simp only [hp,true_and,if_true]
          rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
          rfl
        · simp [hp]
      simp_rw [he]
      rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      change ((ball a 1).card:ℝ)*(((ball a 1).card:ℝ)*(Real.exp (2*localRate)*‖Δ‖))=_
      ring
    _≤_ := by
      unfold HMarkConstant
      have hb : ((ball a 1).card:ℝ)≤12*3^4 := by
        exact_mod_cast (ball_card a 1)
      gcongr

theorem fine_first_H_root (cut:Paper.Lattice N) (U:GaugeField (N*2)) (e:Paper.Lattice N×Fin 4)
    (g:SU2) (a:Component N) (ha:a.1=e.1)
    (hU:Regular (fermionLinks U))
    (hV:Regular (fermionLinks (Function.update U (fineFirst e) (g*U (fineFirst e))))) :
    let Δ:=actualH cut (fermionLinks (Function.update U (fineFirst e) (g*U (fineFirst e))))-
      actualH cut (fermionLinks U)
    rootCost localRate a Δ≤HMarkConstant*‖Δ‖ := by
  have hv := hV
  rw [first_left_change] at hv
  simpa only [first_left_change] using H_change_root cut (fermionLinks U) e (g*fermionLinks U e) hU hv a ha

#print axioms H_change_root
#print axioms fine_first_H_root
end Step18Aux.LocalHeat.Mark
