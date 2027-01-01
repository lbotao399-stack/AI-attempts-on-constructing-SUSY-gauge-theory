import ActualOldOrdinaryPaperProjectionGraphRange432
import ActualOldOrdinaryVariableGraphTransfer432
/-! Original occupied Eq(6): after multiplying exact Xc=sum_l
t_l² X_l by the same actual coarse P_+H column, the principal
term can be solved using P_-H and the true nonprincipal aliases.
No independent fitted coarse vector; principal pole eliminated
before analytic continuation. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix Complex Step17Source.Occupied.Marked
open scoped Matrix BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryProjectedGraphSum432{A:Type*}[Fintype A]
    (t:A→ℂ)(X:A→Matrix (Fin 2) (Fin 2) ℂ)(Xc:Matrix (Fin 2) (Fin 2) ℂ)
    (hX:Xc=∑l,t l^2 • X l)(z:Fin 2→ℂ)(i:Fin 2):
    ∑l,t l^2*(X l *ᵥ z) i=(Xc *ᵥ z) i:=by
  rw [hX]
  simp only [Matrix.mulVec,dotProduct,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem actualOldOrdinaryProjectedGraphPrincipal432{A:Type*}[Fintype A][DecidableEq A]
    (t:A→ℂ)(X:A→Matrix (Fin 2) (Fin 2) ℂ)(Xc:Matrix (Fin 2) (Fin 2) ℂ)
    (hX:Xc=∑l,t l^2 • X l)(H:Matrix (Fin 4) (Fin 4) ℂ)(j:Fin 4)(i:Fin 2)
    (hH:Xc *ᵥ (fun k=>H (actualOldOrdinaryPlusSpin432 k) j)=
      (fun k=>H (actualOldOrdinaryMinusSpin432 k) j))
    (a:A)(ha:t a≠0):
    (X a *ᵥ (fun k=>H (actualOldOrdinaryPlusSpin432 k) j)) i=
      (t a^2)⁻¹*(H (actualOldOrdinaryMinusSpin432 i) j-
        ∑l∈Finset.univ.erase a,t l^2*(X l *ᵥ (fun k=>H (actualOldOrdinaryPlusSpin432 k) j)) i):=by
  have hh:=actualOldOrdinaryProjectedGraphSum432 t X Xc hX
    (fun k=>H (actualOldOrdinaryPlusSpin432 k) j) i
  rw [hH,←Finset.sum_erase_add _ _ (Finset.mem_univ a)] at hh
  have he:t a^2*(X a *ᵥ (fun k=>H (actualOldOrdinaryPlusSpin432 k) j)) i=
      H (actualOldOrdinaryMinusSpin432 i) j-
        ∑l∈Finset.univ.erase a,t l^2*(X l *ᵥ (fun k=>H (actualOldOrdinaryPlusSpin432 k) j)) i:=by
    linear_combination hh
  rw [←he]
  field_simp [ha]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryProjectedGraphSum432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryProjectedGraphPrincipal432
