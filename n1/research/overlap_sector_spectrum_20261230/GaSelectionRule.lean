import GaObservable
import GaAlgebra
import GaValues

/-!
# A selection rule for ordered products of old eigenfields
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorSymmetry
variable {T : Theory}

theorem selection : SelectionClaim := by
  intro T M γ s h G m E p z q l t
  let B := (l.map fun a => z a.1).prod
  let c := (l.map Prod.snd).prod
  have e : act T G B = c • B := by
    unfold B c
    induction l with
    | nil => simp only [List.map_nil,List.prod_nil,one_smul,act_one]
    | cons a l ih =>
      have u := t a (List.mem_cons_self ..)
      have k := ih (fun v hv => t v (List.mem_cons_of_mem _ hv))
      simp only [List.map_cons,List.prod_cons]
      rw [act_mul,covariance s h G m E p z q _ u.1,u.2,map_smul,k,smul_mul_assoc,
        mul_smul_comm,smul_smul]
  refine ⟨e,fun ne => ?_⟩
  have j := state m B
  rw [e,ContinuousLinearMap.smul_apply,inner_smul_right] at j
  have r : (c-1)*⟪(T.Ω : T.H),B T.Ω⟫_ℂ=0 := by rw [sub_mul,one_mul,j,sub_self]
  exact (mul_eq_zero.mp r).resolve_left (sub_ne_zero.mpr ne)

#print axioms SectorSymmetry.selection
end SectorSymmetry
