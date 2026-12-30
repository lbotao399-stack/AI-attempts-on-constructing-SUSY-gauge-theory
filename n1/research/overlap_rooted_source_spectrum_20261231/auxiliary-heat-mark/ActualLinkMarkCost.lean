import ActualFineMarkHRoot

/-! A one-link group multiplication has a uniform operator cost.
Use the owner's exact single-hop jump representation and color
replication norm bound; no number of lattice sites is introduced. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Step18Aux.LocalHeat.Mark
open Paper Matrix YM.CF YM.CF.Lat
open scoped BigOperators Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
variable {N:ℕ+}

def linkCost (g:SU2) : ℝ := ‖adjoint g-1‖
theorem linkCost_nonneg (g:SU2) : 0≤linkCost g := norm_nonneg _

theorem hopping_mark_cost (cut:Paper.Lattice N) (U:GaugeField N)
    (e:Paper.Lattice N×Fin 4) (g:SU2) (i:Fin 4) :
    ‖hopping cut (Function.update U e (g*U e)) i-hopping cut U i‖≤linkCost g := by
  let V:=Function.update U e (g*U e)
  rw [←Paper.shift_is,←Paper.shift_is]
  change ‖shift Paper.adjointHom V cut i-shift Paper.adjointHom U cut i‖≤_
  unfold shift
  rw [←jump_sub]
  apply jump_bound _ _ (linkCost_nonneg _)
  intro x
  simp only [Pi.sub_apply,hop,←smul_sub,norm_smul,seam_norm,one_mul]
  change ‖color Paper.adjointHom (V (x,i))-color Paper.adjointHom (U (x,i))‖≤_
  by_cases h:(x,i)=e
  · rw [h,show V e=g*U e by simp [V]]
    apply (color_comm_cost Paper.adjointHom).trans
    rw [mul_assoc,mul_inv_cancel,mul_one]
    exact le_rfl
  · rw [show V (x,i)=U (x,i) by simp [V,h],sub_self,norm_zero]
    exact linkCost_nonneg _

theorem spin_norm_gamma (cut:Paper.Lattice N) (U:GaugeField N) (i:Fin 4) :
    ‖onSpin (N:=N) (gamma i)‖=1 := by
  have hh := (frame Paper.adjointHom U cut).gamma_norm i
  change ‖spin N (Fin 3) (gammaOp i)‖=1 at hh
  rw [Paper.spin_is] at hh
  exact hh

theorem spin_norm_chir (cut:Paper.Lattice N) (U:GaugeField N) :
    ‖onSpin (N:=N) gammaFive‖=1 := by
  have hh := (frame Paper.adjointHom U cut).chir_norm
  change ‖spin N (Fin 3) grading‖=1 at hh
  rw [Paper.spin_is] at hh
  exact hh

theorem actual_H_mark_cost (cut:Paper.Lattice N) (U:GaugeField N)
    (e:Paper.Lattice N×Fin 4) (g:SU2) :
    ‖actualH cut (Function.update U e (g*U e))-actualH cut U‖≤8*linkCost g := by
  let V:=Function.update U e (g*U e)
  let D:=fun i=>hopping cut V i-hopping cut U i
  change ‖actualH cut V-actualH cut U‖≤_
  have he : actualH cut V-actualH cut U=onSpin gammaFive*
      (∑ i:Fin 4, (-((1/2:ℝ)•(D i+star (D i)))+
         onSpin (gamma i)*((1/2:ℝ)•(D i-star (D i))))) := by
    unfold actualH hermitianWilson wilson
    rw [←mul_sub,add_sub_add_left_eq_sub,←Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [D,star_sub,smul_add,smul_sub,mul_sub]
    abel
  rw [he]
  apply (norm_mul_le ..).trans
  rw [spin_norm_chir cut U,one_mul]
  apply (norm_sum_le ..).trans
  have hD : ∀ i:Fin 4, ‖D i‖≤linkCost g := hopping_mark_cost cut U e g
  calc
    _≤∑ i:Fin 4,2*linkCost g := by
      apply Finset.sum_le_sum
      intro i _
      have h1 : ‖(1/2:ℝ)•(D i+star (D i))‖ ≤linkCost g := by
        rw [norm_smul,Real.norm_eq_abs,show |(1/2:ℝ)|=1/2 by norm_num]
        have h := norm_add_le (D i) (star (D i))
        rw [norm_star] at h
        linarith [hD i]
      have h2 : ‖(1/2:ℝ)•(D i-star (D i))‖≤linkCost g := by
        rw [norm_smul,Real.norm_eq_abs,show |(1/2:ℝ)|=1/2 by norm_num]
        have h := norm_sub_le (D i) (star (D i))
        rw [norm_star] at h
        linarith [hD i]
      apply (norm_add_le ..).trans
      rw [norm_neg]
      have hh := norm_mul_le (onSpin (gamma i)) ((1/2:ℝ)•(D i-star (D i)))
      rw [spin_norm_gamma cut U,one_mul] at hh
      linarith [hh.trans h2]
    _=_ := by simp [nsmul_eq_mul]; ring

theorem actual_fine_H_mark_root (cut:Paper.Lattice N) (U:GaugeField (N*2))
    (e:Paper.Lattice N×Fin 4) (g:SU2) (a:Component N) (ha:a.1=e.1)
    (hU:Regular (fermionLinks U))
    (hV:Regular (fermionLinks (Function.update U (fineFirst e) (g*U (fineFirst e))))) :
    let Δ:=actualH cut (fermionLinks (Function.update U (fineFirst e) (g*U (fineFirst e))))-
      actualH cut (fermionLinks U)
    rootCost localRate a Δ ≤8*HMarkConstant*linkCost g := by
  dsimp only
  apply (fine_first_H_root cut U e g a ha hU hV).trans
  rw [first_left_change]
  apply (mul_le_mul_of_nonneg_left (actual_H_mark_cost cut (fermionLinks U) e g) HMarkConstant_nonneg).trans
  ring_nf
  exact le_rfl

#print axioms hopping_mark_cost
#print axioms actual_H_mark_cost
#print axioms actual_fine_H_mark_root
end Step18Aux.LocalHeat.Mark
