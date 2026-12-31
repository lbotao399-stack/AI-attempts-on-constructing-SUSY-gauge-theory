import TargetReconstruction.Root.AlgebraCharges

set_option linter.unusedSectionVars false

namespace TargetReconstruction.Algebra
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}

/-- The parity rotation acts twice as the identity on labels. -/
theorem par_twice (o : Ops V) (v : V) : o.par (o.par v) = v := by
  have h : ((-1,-1) : SL2 × SL2) * (-1,-1) = 1 := by ext <;> simp
  unfold Ops.par
  rw [← Module.End.mul_apply,← map_mul,h,map_one]
  rfl

/-- The central rotation acts on fields by parity. -/
theorem turn (W : Wightman o T) {x y : Core T} (h : T.poincare 0 (-1) (ev T x) = ev T y)
    (v : V) (f : Test) :
    T.poincare 0 (-1) (ev T (phi T v f x)) = ev T (phi T (o.par v) f y) :=
  W.covariant 0 (-1) (-1) v f f x.val y.val isConj_neg_one
    (fun _ => by simp [lorentz_neg_one]) h

/-- Every word vector has a preimage under parity. -/
theorem preimage (W : Wightman o T) (x : Core T) :
    ∃ y : Core T, T.poincare 0 (-1) (ev T y) = ev T x := by
  obtain ⟨y,hy⟩ := moved W 0 (-1) x
  have h := W.poincare_mul 0 0 (-1) (-1)
  simp [W.poincare_one] at h
  refine ⟨y,?_⟩
  rw [← hy]
  change ((T.poincare 0 (-1)).trans (T.poincare 0 (-1))) (ev T x) = _
  rw [← h]
  rfl

/-- An odd derivation on word vectors acts by a prescribed label variation. -/
structure Action (W : Wightman o T) (A : Module.End ℂ (Core T)) (d : V →ₗ[ℂ] V) : Prop where
  zero : A (vac W) = 0
  rule : ∀ v f x, A (phi T v f x) = phi T (o.par v) f (A x) + phi T (d v) f x
  odd : ∀ v f x, phi T (d (o.par v)) f x = -phi T (o.par (d v)) f x

/-- Covariance of a charge supplies the parity sign of its field variation. -/
theorem action (W : Wightman o T) {q : T.domain →ₗ[ℂ] T.H} {d : V →ₗ[ℂ] V} (O : Odd o T q d) :
    ∃ A : Module.End ℂ (Core T), (∀ x, q x.val = ev T (A x)) ∧ Action W A d := by
  obtain ⟨A,hA⟩ := restrict_charge W O
  have rule (v : V) (f : Test) (x : Core T) :
      A (phi T v f x) = phi T (o.par v) f (A x) + phi T (d v) f x := by
    apply ev_inj
    rw [← hA,step W O x (A x) (hA x) v f]
  refine ⟨A,hA,ev_inj (by rw [← hA,O.zero,map_zero]),rule,?_⟩
  intro v f x
  obtain ⟨u,hu⟩ := preimage W x
  have ha : T.poincare 0 (-1) (ev T (A u)) = ev T (-A x) := by
    rw [← hA,map_neg,← hA,O.sign u x hu]
  have h := O.sign _ _ (turn W hu v f)
  rw [hA,hA,rule,rule,map_add,map_add,turn W ha,turn W hu,map_neg,map_neg,
    map_add,neg_add] at h
  apply ev_inj
  rw [map_neg]
  exact (neg_eq_iff_eq_neg.mp (add_left_cancel h.symm))

variable {A B : Module.End ℂ (Core T)} {d b : V →ₗ[ℂ] V}

/-- The sum of the two compositions acts as an ordinary derivation. -/
theorem bracket {W : Wightman o T} (a : Action W A d) (c : Action W B b)
    (v : V) (f : Test) (x : Core T) :
    A (B (phi T v f x)) + B (A (phi T v f x)) =
      phi T v f (A (B x) + B (A x)) + (phi T (d (b v)) f x + phi T (b (d v)) f x) := by
  rw [c.rule,a.rule,map_add,map_add,a.rule,a.rule,c.rule,c.rule,
    par_twice,a.odd,c.odd,map_add]
  abel

/-- The bracket is determined by any linear map with matching vacuum and field identities. -/
theorem identify {W : Wightman o T} (a : Action W A d) (c : Action W B b)
    (P : Core T →ₗ[ℂ] T.H) (hP : P (vac W) = 0)
    (hf : ∀ v f x y, P x = ev T y → P (phi T v f x) =
      ev T (phi T v f y + (phi T (d (b v)) f x + phi T (b (d v)) f x))) (x : Core T) :
    P x = ev T (A (B x) + B (A x)) := by
  induction x using induction_core W with
  | hv => simp [a.zero,c.zero,hP]
  | hf v f x ih => rw [bracket a c]; exact hf v f _ _ ih
  | hz => simp
  | ha _ _ h k => simp only [map_add,h,k]; abel
  | hs r _ h => simp only [map_smul,h,map_add,smul_add]

end
end TargetReconstruction.Algebra
