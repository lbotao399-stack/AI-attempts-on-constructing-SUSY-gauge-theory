import XuGap.AngularLift
import XuGap.AngularTests

/-!
# Angular displacement at fixed w

The mean and the remaining angular modes are separated at the
Euclidean point. Use one one-form test for the two primitives.
The test is independent of the null direction.
-/

open Filter

noncomputable section

namespace XuGap

variable {Ω A B Z I V : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]
  {P : Separated I V} (D : AngularExpansion Ω A B)

/-- Q and T are the signed transfers of q and ∂ to separated probes.
The equation is the tested displacement before taking the finite part. -/
structure AngularMotion (N : AngularWord P (B × Z)) (z : Z) (p q : Module.End ℂ V) where
  U : AngularWord P A
  M : AngularWord P B
  T : I → I
  Q : I → I
  hp : ∀ i v, P.eval i (p v) = P.eval (T i) v
  hq : ∀ i v, P.eval i (q v) = P.eval (Q i) v
  motion : ∀ b i, U.test (D.d b) i =ᶠ[atTop] N.test (b,z) (T i) + M.test b (Q i)

variable {D} {N : AngularWord P (B × Z)} {z : Z} {p q : Module.End ℂ V}
  [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
  (G : AngularMotion D N z p q) (F : FinitePart) (w : Ω)

def AngularMotion.primitive : V := G.M.part F (D.lift w)

theorem AngularMotion.displacement (L : B → I → ℝ → Z →ₗ[ℂ] ℂ)
    (h : ∀ b i u, N.test (b,u) i =ᶠ[atTop] fun t => L b i t u) :
    G.U.part F (D.ev w) =
      p (N.linear F (D.lift w) L h z) + q (G.primitive F w) := by
  rw [← D.evaluation w]
  exact G.U.motion F N G.M _ _ z p q G.T G.Q G.hp G.hq (G.motion _)

omit [AddCommGroup Z] [Module ℂ Z] in
/-- The even character and eigenvalue can be tested independently. -/
theorem AngularMotion.fixed (S : Module.End ℂ V) (c : ℂ)
    (h : ∀ b k, S (G.M.field b k) = c • G.M.field b k) :
    S (G.primitive F w) = c • G.primitive F w :=
  G.M.covariance F S id c h _

omit [AddCommGroup Z] [Module ℂ Z] in
theorem AngularMotion.weight (S : Module.End ℂ V) (c : ℂ)
    (T : Module.End ℂ B) (R R' : Module.End ℂ A)
    (hd : ∀ b, D.d (T b) = R (D.d b))
    (hd' : ∀ b, D.d (LinearMap.adjoint T b) = R' (D.d b))
    (hw : R (D.ev w) = D.ev w)
    (h : ∀ b k, S (G.M.field b k) = c • G.M.field (T b) k) :
    S (G.primitive F w) = c • G.primitive F w := by
  rw [AngularMotion.primitive, G.M.covariance F S T c h,
    D.stabilizer w T R R' hd hd' hw]

end XuGap
