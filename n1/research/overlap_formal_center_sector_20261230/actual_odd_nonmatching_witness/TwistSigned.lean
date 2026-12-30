import TwistTensor

/-! Permutations and reversed signed hops. A single reversed direction
reverses the oriented phase. Two reversals preserve it. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

def signedSite (N : Side) (l : Label) (p : Equiv.Perm Axis) (s : Axis → Bool) (i : Axis) :
    Op (Site N) :=
  if s i then star (siteHop (N:=N) (angle l 0) (0,0) (p i))
  else siteHop (N:=N) (angle l 0) (0,0) (p i)

variable {I : Type} [Fintype I] [DecidableEq I]

theorem twist_flip_left (U V : Op I) (q : ℂ) (h : U ∈ unitary (Op I))
    (w : U * V = q • (V * U)) : V * star U = q • (star U * V) := by
  calc
    _ = star U * (U * V) * star U := by rw [← mul_assoc,h.1,one_mul]
    _ = _ := by rw [w,mul_smul_comm,smul_mul_assoc,mul_assoc,mul_assoc,h.2,mul_one]

theorem twist_flip_right (U V : Op I) (q : ℂ) (h : V ∈ unitary (Op I))
    (w : U * V = q • (V * U)) : star V * U = q • (U * star V) := by
  calc
    _ = star V * (U * V) * star V := by rw [mul_assoc,mul_assoc,h.2,mul_one]
    _ = _ := by rw [w,mul_smul_comm,smul_mul_assoc,← mul_assoc,h.1,one_mul]

theorem twist_site_phase (N : Side) (l : Label) (i j : Axis) :
    let A := siteHop (N:=N) (angle l 0) (0,0)
    A i * A j = cartanPhase (strength N * (fluxM l i j : ℝ)) (0,0) • (A j * A i) := by
  have a := magnetic_shift N l 0 (0,0) i j
  simp only [line_site_hop,op_kron_mul,mul_one,← Matrix.smul_kronecker] at a
  exact site_tensor_injective _ _ a

theorem signed_site_unit (N : Side) (l : Label) (p : Equiv.Perm Axis)
    (s : Axis → Bool) (i : Axis) : signedSite N l p s i ∈ unitary (Op (Site N)) := by
  unfold signedSite
  split
  · exact twist_star_unit _ (site_unitary _ _ _)
  exact site_unitary _ _ _

theorem signed_site_period (N : Side) (n : ℕ) (even : N.val = 2*n)
    (l : Label) (p : Equiv.Perm Axis) (s : Axis → Bool) (i : Axis) :
    signedSite N l p s i ^ (N.val^2) = 1 := by
  unfold signedSite
  split
  · rw [← star_pow,site_period n even,star_one]
  exact site_period n even _ _

theorem signed_site_phase (N : Side) (l c : Label) (p : Equiv.Perm Axis)
    (s : Axis → Bool) (i j : Axis)
    (lift : (if s i then -1 else 1) * (if s j then -1 else 1) *
      fluxM l (p i) (p j) = fluxM c i j) :
    let A := signedSite N l p s
    A i * A j = cartanPhase (strength N * (fluxM c i j : ℝ)) (0,0) • (A j * A i) := by
  let U := siteHop (N:=N) (angle l 0) (0,0)
  have hu (k) : U k ∈ unitary (Op (Site N)) := site_unitary _ _ _
  have a := twist_site_phase N l (p i) (p j)
  have b := twist_site_phase N l (p j) (p i)
  rw [flux_skew l (p i) (p j)] at b
  dsimp only
  rw [← lift]
  cases hi : s i <;> cases hj : s j <;> simp only [signedSite,hi,hj,Bool.false_eq_true,
    if_false,if_true,one_mul,mul_one,neg_one_mul,neg_neg]
  · exact a
  · exact twist_flip_left _ _ _ (hu (p j)) b
  · exact twist_flip_right _ _ _ (hu (p i)) b
  · exact twist_flip_left _ _ _ (hu (p j)) (twist_flip_left _ _ _ (hu (p i)) a)

theorem signed_site (N : Side) (n : ℕ) (even : N.val = 2*n)
    (l c : Label) (p : Equiv.Perm Axis) (s : Axis → Bool)
    (hc : c = pathLabel ∨ c = triangleLabel)
    (lift : ∀ i j, (if s i then -1 else 1) * (if s j then -1 else 1) *
      fluxM l (p i) (p j) = fluxM c i j) :
    ∃ X : Op (Site N), X ∈ unitary (Op (Site N)) ∧
      ∀ i, signedSite N l p s i * X = X * siteHop (N:=N) (angle c 0) (0,0) i := by
  let A := signedSite N l p s
  have act (i j : Axis) (h : fluxM c i j = 1) :
      A i * A j = thetaQ (fluxAngle N) • (A j * A i) := by
    have a := signed_site_phase N l c p s i j (lift i j)
    have q : cartanPhase (strength N * (1:ℤ)) (0,0) = thetaQ (fluxAngle N) := by
      simp [cartanPhase,fluxAngle,thetaQ]
    rw [h,q] at a
    exact a
  have flat (i j : Axis) (h : fluxM c i j = 0) : Commute (A i) (A j) := by
    have a := signed_site_phase N l c p s i j (lift i j)
    have q : cartanPhase (strength N * (0:ℤ)) (0,0) = 1 := by simp [cartanPhase]
    simpa only [h,q,one_smul,Commute,SemiconjBy] using a
  have pu := signed_site_unit N l p s
  have pc := signed_site_period N n even l p s
  rcases hc with rfl | rfl
  · obtain ⟨_,_,a,b,d,e,f,g⟩ := path_table
    exact path_change n even A _ pu (site_unitary _ _) pc (site_period n even pathLabel)
      ⟨act 0 1 a,act 0 2 b,act 2 3 d,flat 0 3 e,flat 1 2 f,flat 1 3 g⟩
      (path_site_weyl N 0)
  obtain ⟨_,_,a,b,d,e,f,g⟩ := triangle_table
  exact triangle_change n even A _ pu (site_unitary _ _) pc (site_period n even triangleLabel)
    ⟨act 0 1 a,act 0 2 b,act 3 0 d,act 2 3 e,flat 1 2 f,flat 1 3 g⟩
    (triangle_site_weyl N 0)

#print axioms twist_flip_left
#print axioms twist_flip_right
#print axioms twist_site_phase
#print axioms signed_site_unit
#print axioms signed_site_period
#print axioms signed_site_phase
#print axioms signed_site
end Actual1655.EvenFlux
