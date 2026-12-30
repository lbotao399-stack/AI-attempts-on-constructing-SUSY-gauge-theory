import XuGap.BoostSelection
import XuGap.WilsonOperations

/-!
# Primitives in a bounded region at unit separation

The source weighted space is E. Each map in tests is a linear
locality test after a compact time smear. One can vary the smear,
the separated probe and the two external vectors. Fixed boosts and
parity act on E. The maps from point fields need only be compatible
on the finite list of local tensors used in the calculation.
-/

open Filter

noncomputable section

namespace XuGap

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

variable [NormedSpace ℝ E] [CompleteSpace E] (F : FinitePart)

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {q : Module.End ℂ V}

variable {Ω A B I Z : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B]
  {D : AngularExpansion Ω A B} {P : Separated I V}
  {N : AngularWord P (B × Z)} {z : Z} {p : Module.End ℂ V}
  [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]

theorem AngularMotion.point_weights (G : AngularMotion D N z p q) (w : Ω) (J : PointBoost q)
    (hpar : ∀ b k, J.parity (G.M.field b k) = G.M.field b k)
    (hstab : ∀ t, ∃ (T : Module.End ℂ B) (R R' : Module.End ℂ A),
      (∀ b, D.d (T b) = R (D.d b)) ∧
      (∀ b, D.d (LinearMap.adjoint T b) = R' (D.d b)) ∧ R (D.ev w) = D.ev w ∧
      ∀ b k, J.act t (G.M.field b k) = (Real.exp (t*2) : ℂ) • G.M.field (T b) k) :
    J.parity (G.primitive F w) = G.primitive F w ∧ J.Weight 2 (G.primitive F w) := by
  refine ⟨?_, fun t => ?_⟩
  · simpa only [one_smul] using G.fixed F w J.parity 1 (fun b k => by
      rw [hpar, one_smul])
  · obtain ⟨T,R,R',hd,ha,he,h⟩ := hstab t
    exact G.weight F w (J.act t) _ T R R' hd ha he h

end XuGap
