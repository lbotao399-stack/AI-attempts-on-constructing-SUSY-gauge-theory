import KSitePower

/-! Reduction of the complete graph using the actual magnetic line shifts. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I : Type} [Fintype I] [DecidableEq I]

def KReduced (P : Axis → Op I) (q : ℂ) : Prop :=
    P 0 * P 1 = q • (P 1 * P 0) ∧ Commute (P 0) (P 2) ∧
    P 0 * P 3 = q • (P 3 * P 0) ∧ P 1 * P 2 = q • (P 2 * P 1) ∧
    P 1 * P 3 = q • (P 3 * P 1) ∧ Commute (P 2) (P 3)

def kShift (N : Side) (i : Axis) : Op (Site N) :=
  let P := siteHop (N:=N) (angle fullLabel (kOffset N)) (0,0)
  if i = 2 then star (P 1) * P 2 else P i

theorem k_shift_unit (N : Side) (i : Axis) : kShift N i ∈ unitary (Op (Site N)) := by
  dsimp only [kShift]
  split
  · exact (unitary _).mul_mem (twist_star_unit _ (site_unitary _ _ _)) (site_unitary _ _ _)
  exact site_unitary _ _ _

theorem k_site_act (N : Side) (l : Label) (α : Axis → ℝ) (i j : Axis)
    (a : fluxM l i j = 1) :
    let P := siteHop (N:=N) (angle l α) (0,0)
    P i * P j = thetaQ (fluxAngle N) • (P j * P i) := by
  have h := magnetic_shift N l α (0,0) i j
  have q : cartanPhase (strength N * (1:ℤ)) (0,0) = thetaQ (fluxAngle N) := by
    simp [cartanPhase,fluxAngle,thetaQ]
  simp only [line_site_hop,op_kron_mul,mul_one,← Matrix.smul_kronecker,a,q] at h
  exact site_tensor_injective _ _ h

theorem k_shift_period (N : Side) (n : ℕ) (even : N.val = 2*n) (i : Axis) :
    kShift N i ^ (N.val^2) = 1 := by
  dsimp only [kShift]
  by_cases h : i = 2
  · subst i
    simp only [if_true,k_offset_site,if_neg (by decide : (1:Axis) ≠ 2),mul_smul_comm]
    have vc := k_site_act N fullLabel 0 1 2 k_full_table.2.2.2.2.2.1
    have ev : Even (N.val^2) := ⟨n*N.val,by rw [sq,even]; ring⟩
    apply k_power_period _ _ _ _ _ ev
    · rw [k_half_square]
      exact (phase_primitive N).pow_eq_one
    · rw [← star_pow,site_period n even,star_one]
    · exact site_period n even fullLabel 2
    rw [k_half_square]
    exact twist_flip_left _ _ _ (site_unitary _ _ _) vc
  rw [if_neg h,k_offset_site,if_neg h,site_period n even]

theorem k_shift_weyl (N : Side) : KReduced (kShift N) (thetaQ (fluxAngle N)) := by
  let A := siteHop (N:=N) (angle fullLabel (kOffset N)) (0,0)
  let q := thetaQ (fluxAngle N)
  obtain ⟨_,_,a,b,c,d,e,f⟩ := k_full_table
  have act := k_site_act N fullLabel (kOffset N)
  have hv : A 1 ∈ unitary (Op (Site N)) := site_unitary _ _ _
  have back : star (A 1) * A 0 = q • (A 0 * star (A 1)) :=
    twist_flip_right _ _ _ hv (act 0 1 a)
  have next : A 3 * star (A 1) = q • (star (A 1) * A 3) :=
    twist_flip_left _ _ _ hv (act 1 3 e)
  refine ⟨act 0 1 a,?_,act 0 3 c,?_,act 1 3 e,?_⟩
  · change A 0 * (star (A 1) * A 2) = star (A 1) * A 2 * A 0
    apply smul_right_injective (Op (Site N)) (show q ≠ 0 from Complex.exp_ne_zero _)
    dsimp only
    rw [← mul_assoc,← smul_mul_assoc,← back,mul_assoc,act 0 2 b,mul_smul_comm,mul_assoc]
  · change A 1 * (star (A 1) * A 2) = q • (star (A 1) * A 2 * A 1)
    rw [← mul_assoc,hv.2,one_mul,mul_assoc,← mul_smul_comm,← act 1 2 d,
      ← mul_assoc,hv.1,one_mul]
  · change (star (A 1) * A 2) * A 3 = A 3 * (star (A 1) * A 2)
    rw [mul_assoc,act 2 3 f,mul_smul_comm,← mul_assoc,← smul_mul_assoc,← next,mul_assoc]

theorem k_reduced_weyl (N : Side) :
    KReduced (siteHop (N:=N) (angle reducedLabel 0) (0,0)) (thetaQ (fluxAngle N)) := by
  obtain ⟨_,_,a,b,c,d,e,f⟩ := k_reduced_table
  have act := k_site_act N reducedLabel 0
  have flat (i j : Axis) (h : fluxM reducedLabel i j = 0) :
      let U := siteHop (N:=N) (angle reducedLabel 0) (0,0)
      Commute (U i) (U j) := by
    have w := twist_site_phase N reducedLabel i j
    have q : cartanPhase (strength N * (0:ℤ)) (0,0) = 1 := by simp [cartanPhase]
    simpa only [h,q,one_smul,Commute,SemiconjBy] using w
  exact ⟨act 0 1 a,flat 0 2 b,act 0 3 c,act 1 2 d,act 1 3 e,flat 2 3 f⟩

#print axioms k_shift_unit
#print axioms k_site_act
#print axioms k_shift_period
#print axioms k_shift_weyl
#print axioms k_reduced_weyl
end Actual1655.EvenFlux
