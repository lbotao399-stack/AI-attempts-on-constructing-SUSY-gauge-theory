import LatticeGap.Fields
import TotalJets.Leibniz

/-! # Directional derivatives in algebras without a chosen topology -/

noncomputable section
namespace TotalJets
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000

open Filter Topology Function LatticeGap
open XuGap.ActualFiniteSU2OverlapU01

section
open scoped ContDiff
variable {n : ℕ} {P Q : Raw} {μ ν : Fin 4}
variable {U A B : Type}
variable [NormedAddCommGroup U] [NormedSpace ℝ U]
variable [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
variable {x v : U}
variable {f h : U → A} {a b : A}

/-! Directional jets with values in an algebraic complex vector space. -/

/-- A finite sum of scalar smooth coefficients times fixed vectors.
No topology on the possibly infinite dimensional target is required. -/
inductive Flow (x v : U) : (U → A) → A → Prop
  | atom (z : U → ℂ) (u : A) (hz : ContDiff ℝ ∞ z) :
      Flow x v (fun y => z y • u) (fderiv ℝ z x v • u)
  | add {f g : U → A} {a b : A} :
      Flow x v f a → Flow x v g b → Flow x v (fun y => f y + g y) (a + b)

theorem Flow.const (x v : U) (a : A) : Flow x v (fun _ => a) 0 := by
  simpa using Flow.atom (x := x) (v := v) (fun _ => 1) a contDiff_const

theorem Flow.map (d : Flow x v f a) (L : A →ₗ[ℂ] B) :
    Flow x v (fun y => L (f y)) (L a) := by
  induction d with
  | atom z u hz => simpa only [map_smul] using (Flow.atom (x := x) (v := v) z (L u) hz)
  | add _ _ g h => simpa only [map_add] using g.add h

theorem Flow.sum {ι : Type*} (s : Finset ι) (f : ι → U → A) (a : ι → A)
    (d : ∀ j ∈ s, Flow x v (f j) (a j)) :
    Flow x v (fun y => ∑ j ∈ s, f j y) (∑ j ∈ s, a j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Flow.const x v (0 : A)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (d _ (Finset.mem_insert_self _ _)).add (ih fun j hj => d j (Finset.mem_insert_of_mem hj))

theorem Flow.scalar (d : Flow x v f a) (L : Module.Dual ℂ A) :
    ContDiff ℝ ∞ (fun y => L (f y)) ∧ fderiv ℝ (fun y => L (f y)) x v = L a := by
  induction d with
  | atom z u hz =>
    simp only [map_smul, smul_eq_mul]
    refine ⟨hz.mul contDiff_const, ?_⟩
    rw [fderiv_mul_const (hz.differentiable (by simp) x)]
    simp [mul_comm]
  | add _ _ g h =>
    simp only [map_add]
    refine ⟨g.1.add h.1, ?_⟩
    have t := (g.1.differentiable (by simp) x).hasFDerivAt.add
      (h.1.differentiable (by simp) x).hasFDerivAt
    exact (congrArg (fun m : U →L[ℝ] ℂ => m v) t.fderiv).trans (congrArg₂ (· + ·) g.2 h.2)

theorem Flow.unique (d : Flow x v f a) (d' : Flow x v f b) : a = b := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ (a - b)).mp
  intro L
  rw [map_sub, ← (d.scalar L).2, ← (d'.scalar L).2, sub_self]

/-! Ordered Leibniz law for smooth coefficients and noncommuting vectors. -/

theorem Flow.scale (d : Flow x v f a) {z : U → ℂ} (hz : ContDiff ℝ ∞ z) :
    Flow x v (fun y => z y • f y) (fderiv ℝ z x v • f x + z x • a) := by
  induction d with
  | atom r u hr =>
    have t := (hz.differentiable (by simp) x).hasFDerivAt.mul
      (hr.differentiable (by simp) x).hasFDerivAt
    have e : fderiv ℝ (fun y => z y * r y) x v =
        fderiv ℝ z x v * r x + z x * fderiv ℝ r x v := by
      rw [t.fderiv]
      simp [add_comm, mul_comm]
    simpa only [e, add_smul, mul_smul] using
      Flow.atom (x := x) (v := v) (fun y => z y * r y) u (hz.mul hr)
  | add _ _ g h => simpa only [smul_add, add_add_add_comm] using g.add h

variable {C : Type} [Ring C] [Algebra ℂ C]

theorem Flow.mul {f h : U → C} {a b : C} (d : Flow x v f a) (d' : Flow x v h b) :
    Flow x v (fun y => f y * h y) (a * h x + f x * b) := by
  induction d with
  | atom z u hz =>
    simpa only [smul_mul_assoc] using
      (d'.map (Algebra.lmul ℂ C u)).scale hz
  | add _ _ g h => simpa only [add_mul, add_add_add_comm] using g.add h

end

section
open LatticeDag.Symmetry
open scoped ContDiff
variable {n : ℕ} {P Q : Raw} {μ ν : Fin 4}
variable {g : Factor → Raw}
variable {U C : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
variable [Ring C] [Algebra ℂ C] {x v : U}

/-! Specialize the universal differential to a varying reading of the free factors. -/

theorem lift_flow (J : U → Raw →ₐ[ℂ] C) (g : Factor → Raw)
    (e : ∀ p, Flow x v (fun y => J y (FreeAlgebra.ι ℂ p)) (J x (g p))) (P : Raw) :
    Flow x v (fun y => J y P) (J x (extend g P)) := by
  induction P using FreeAlgebra.induction with
  | grade0 r =>
    simpa only [extend_scalar, map_zero, AlgHom.commutes] using
      Flow.const x v (algebraMap ℂ C r)
  | grade1 p => rw [extend_generator]; exact e p
  | mul P Q d d' =>
    simp only [extend_mul, map_mul, map_add]
    exact d.mul d'
  | add P Q d d' =>
    simp only [map_add]
    exact d.add d'

theorem identity_flow (J : U → Raw →ₐ[ℂ] Raw) (g : Factor → Raw) (h : J x = AlgHom.id ℂ Raw)
    (e : ∀ p, Flow x v (fun y => J y (FreeAlgebra.ι ℂ p)) (g p))
    (P : Raw) (a : ∀ y, J y P = P) :
    extend g P = 0 := by
  have d := lift_flow (x := x) (v := v) J g (fun p => by rw [h]; exact e p) P
  simp only [a, h, AlgHom.id_apply] at d
  exact d.unique (Flow.const x v P)

end

#print axioms TotalJets.Flow
#print axioms TotalJets.Flow.const
#print axioms TotalJets.Flow.map
#print axioms TotalJets.Flow.sum
#print axioms TotalJets.Flow.scalar
#print axioms TotalJets.Flow.unique
#print axioms TotalJets.Flow.scale
#print axioms TotalJets.Flow.mul
#print axioms TotalJets.lift_flow
#print axioms TotalJets.identity_flow

end TotalJets
end
