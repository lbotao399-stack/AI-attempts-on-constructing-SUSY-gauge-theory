import TwistPairs

/-! Compare the two physical site systems through the same rectangular clock basis. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem twist_unit (B D : Matrix I J ℂ) (bb : B * Bᴴ = 1) (dd : Dᴴ * D = 1) :
    B * Dᴴ ∈ unitary (Op I) := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change B * Dᴴ * (B * Dᴴ)ᴴ = 1
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,← Matrix.mul_assoc,
    Matrix.mul_assoc B Dᴴ,dd,Matrix.mul_one,bb]

theorem twist_transport (B D : Matrix I J ℂ) (dd : D * Dᴴ = 1) (dg : Dᴴ * D = 1)
    (P M : Op I) (K : Op J) (p : P * B = B * K) (m : M * D = D * K) :
    P * (B * Dᴴ) = B * Dᴴ * M := by
  have e : Dᴴ * M = K * Dᴴ := by
    calc
      _ = Dᴴ * (M * D) * Dᴴ := by rw [Matrix.mul_assoc,Matrix.mul_assoc,dd,Matrix.mul_one]
      _ = _ := by rw [m,← Matrix.mul_assoc,dg,Matrix.one_mul]
  rw [← Matrix.mul_assoc,p,Matrix.mul_assoc,← e,Matrix.mul_assoc]

def TwistRelations (P : Axis → Op I) (q : ℂ) : Prop :=
    P 0 * P 1 = q • (P 1 * P 0) ∧ P 0 * P 2 = q • (P 2 * P 0) ∧
    P 2 * P 3 = q • (P 3 * P 2) ∧ Commute (P 0) (P 3) ∧
    Commute (P 1) (P 2) ∧ Commute (P 1) (P 3)

theorem twist_site (N : Side) (n : ℕ) (even : N.val = 2*n)
    (P : Axis → Op (Site N)) (pu : ∀ i, P i ∈ unitary (Op (Site N)))
    (period : ∀ i, P i^(N.val^2) = 1)
    (rel : TwistRelations P (thetaQ (fluxAngle N))) :
    let M := fun i => siteHop (N:=N) (angle (pairedLabel .direct) 0) (0,0) i
    ∃ X : Op (Site N), X ∈ unitary (Op (Site N)) ∧
      P 0 * X = X * M 0 ∧ P 1 * X = X * M 1 ∧
      star (P 1) * P 2 * X = X * M 2 ∧ P 3 * X = X * M 3 := by
  let M := fun i => siteHop (N:=N) (angle (pairedLabel .direct) 0) (0,0) i
  let q := thetaQ (fluxAngle N)
  obtain ⟨k,dim⟩ : ∃ k : ℕ, k+1 = N.val^2 :=
    ⟨N.val^2-1,Nat.sub_add_cancel (pow_pos N.property 2)⟩
  have size : Fintype.card (Site N) = (k+1)^2 := by rw [clock_size,dim]
  have prim : IsPrimitiveRoot q (k+1) := by rw [dim]; exact phase_primitive N
  have mu (i) : M i ∈ unitary (Op (Site N)) := site_unitary _ _ _
  have pc (i) : P i^(k+1) = 1 := by rw [dim]; exact period i
  have mc (i) : M i^(k+1) = 1 := by rw [dim]; exact site_period n even (pairedLabel .direct) i
  obtain ⟨a,b,c,d,e,f⟩ := rel
  obtain ⟨st,us,vs⟩ := twist_pairs (P 0) (P 1) (P 2) (P 3) q (Complex.exp_ne_zero _)
    (pu 1) a b c e f
  have su := (unitary _).mul_mem (twist_star_unit _ (pu 1)) (pu 2)
  have sc := twist_period _ _ (pu 1) e _ (pc 1) (pc 2)
  obtain ⟨B,bb,_,bp,bv,bs,bt⟩ := double_clock (P 0) (P 1) (star (P 1) * P 2) (P 3)
    q prim size (pu 0) (pu 1) su (pu 3) a st us d vs f (pc 0) (pc 1) sc (pc 3)
  obtain ⟨r,s,t,u,v,w⟩ := site_weyl N .direct 0
  obtain ⟨D,dd,dg,dp,dv,ds,dt⟩ := double_clock (M 0) (M 1) (M 2) (M 3)
    q prim size (mu 0) (mu 1) (mu 2) (mu 3) r s t u v w (mc 0) (mc 1) (mc 2) (mc 3)
  exact ⟨B * Dᴴ,twist_unit B D bb dg,twist_transport B D dd dg _ _ _ bp dp,
    twist_transport B D dd dg _ _ _ bv dv,twist_transport B D dd dg _ _ _ bs ds,
    twist_transport B D dd dg _ _ _ bt dt⟩

#print axioms twist_unit
#print axioms twist_transport
#print axioms twist_site
end Actual1655.EvenFlux
