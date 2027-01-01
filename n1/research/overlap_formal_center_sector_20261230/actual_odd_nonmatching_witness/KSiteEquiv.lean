import KSiteTable

/-! Use the signed axis order (1,2,-0,-3) only to construct the site basis.
The resulting physical equivalence fixes the spin coordinates. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I : Type} [Fintype I] [DecidableEq I]

def kOrder (P : Axis → Op I) : Axis → Op I :=
  ![P 1,P 2,star (P 0),star (P 3)]

theorem k_order_unit (P : Axis → Op I) (h : ∀ i, P i ∈ unitary (Op I)) (i : Axis) :
    kOrder P i ∈ unitary (Op I) := by
  fin_cases i
  · exact h 1
  · exact h 2
  · exact twist_star_unit _ (h 0)
  · exact twist_star_unit _ (h 3)

theorem k_order_period (P : Axis → Op I) (m : ℕ) (h : ∀ i, P i^m = 1) (i : Axis) :
    kOrder P i ^ m = 1 := by
  fin_cases i
  · exact h 1
  · exact h 2
  · change star (P 0) ^ m = 1
    rw [← star_pow,h,star_one]
  · change star (P 3) ^ m = 1
    rw [← star_pow,h,star_one]

theorem k_order_rel (P : Axis → Op I) (q : ℂ) (u : ∀ i, P i ∈ unitary (Op I))
    (h : KReduced P q) : TriangleRelations (kOrder P) q := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  exact ⟨d,twist_flip_left _ _ _ (u 0) a,twist_flip_right _ _ _ (u 3) e,
    twist_flip_left _ _ _ (u 3) (twist_flip_left _ _ _ (u 0) c),
    (twist_comm _ _ (u 0) b).symm,(twist_comm _ _ (u 3) f.symm).symm⟩

theorem k_site_equiv (N : Side) (n : ℕ) (even : N.val = 2*n) :
    let Q := siteHop (N:=N) (angle reducedLabel 0) (0,0)
    ∃ X : Op (Site N), X ∈ unitary (Op (Site N)) ∧ ∀ i, kShift N i * X = X * Q i := by
  let P := kShift N
  let Q := siteHop (N:=N) (angle reducedLabel 0) (0,0)
  have pu := k_shift_unit N
  have qu (i) : Q i ∈ unitary (Op (Site N)) := site_unitary _ _ _
  obtain ⟨X,hx,t⟩ := triangle_change n even (kOrder P) (kOrder Q)
    (k_order_unit _ pu) (k_order_unit _ qu)
    (k_order_period _ _ (k_shift_period N n even))
    (k_order_period _ _ (site_period n even reducedLabel))
    (k_order_rel _ _ pu (k_shift_weyl N)) (k_order_rel _ _ qu (k_reduced_weyl N))
  refine ⟨X,hx,?_⟩
  intro i
  fin_cases i
  · have a := clock_intertwine_star X hx.2 hx.1 (star (P 0)) (star (Q 0)) (t 2)
    rw [star_star,star_star] at a
    exact a
  · exact t 0
  · exact t 1
  · have a := clock_intertwine_star X hx.2 hx.1 (star (P 3)) (star (Q 3)) (t 3)
    rw [star_star,star_star] at a
    exact a

theorem k_untwist_site (N : Side) (i : Axis) :
    (untwist (firstLine N fullLabel (kOffset N))).T i = kShift N i ⊗ₖ (1:Op ScalarSpin) := by
  rw [untwist_T,kShift]
  split <;> simp only [firstLine,line_site_hop,op_star_kron,star_one,op_kron_mul,mul_one]

theorem k_equiv (N : Side) (n : ℕ) (even : N.val = 2*n) :
    let W := untwist (firstLine N fullLabel (kOffset N))
    let V := firstLine N reducedLabel 0
    ∃ X : Op (LineSite N), X ∈ unitary (Op (LineSite N)) ∧
      W.H * X = X * V.H ∧ W.chir * X = X * V.chir := by
  obtain ⟨X,hx,t⟩ := k_site_equiv N n even
  exact twist_tensor (untwist (firstLine N fullLabel (kOffset N))) (firstLine N reducedLabel 0)
    (kShift N) (siteHop (N:=N) (angle reducedLabel 0) (0,0)) gammaOp gammaOp
    (k_untwist_site N) (fun i => line_site_hop _ _ i) (fun _ => rfl) (fun _ => rfl) rfl rfl
    X 1 hx (unitary _).one_mem t (fun _ => by rw [mul_one,one_mul]) (by rw [mul_one,one_mul])

#print axioms k_order_unit
#print axioms k_order_period
#print axioms k_order_rel
#print axioms k_site_equiv
#print axioms k_untwist_site
#print axioms k_equiv
end Actual1655.EvenFlux
