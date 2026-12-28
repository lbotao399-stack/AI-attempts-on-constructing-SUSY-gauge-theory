import XuGap.AnalyticRows

/-!
# Continue finite tensor covariance from real Euclidean angles

The curve records tensor and position matrices, independently of
all expansion coefficients. Only the unintegrated sum on the real
axis must pass the symmetry test.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

attribute [local instance] sphere_compact

attribute [local instance] angularHilbert_finite
variable {d m : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

variable {T : PolynomialRows V d m} {S : Momentum ≃ₗᵢ[ℝ] Momentum}
    {D : Module.End ℂ V} {K : Module.End ℂ (SlotSpace m)}

structure TensorCurve (V : Type) [AddCommGroup V] [Module ℂ V] (m : ℕ) where
  rot : ℝ → Momentum ≃ₗᵢ[ℝ] Momentum
  xyz : ℂ → CartMatrix
  spin : ℂ → Module.End ℂ V
  slots : ℂ → Module.End ℂ (SlotSpace m)
  realTurn : ∀ t : ℝ, xyz t = wickMatrix (rot t)
  position : ∀ a b, Differentiable ℂ (fun z => xyz z a b)
  output : ∀ v (k : V →ₗ[ℂ] ℂ), Differentiable ℂ (fun z => k (spin z v))
  input : ∀ x i, Differentiable ℂ (fun z => slots z x i)

variable (U : TensorCurve V m)

def TensorCurve.covariant (T : PolynomialRows V d m) : Prop :=
  ∀ t : ℝ, T.respects (U.rot t) (U.spin t) (U.slots t)

theorem TensorCurve.continue_row (h : U.covariant T) (z : ℂ) (j : Fin T.n)
    (p : ModeInput d) (a b : Fin m) :
    U.spin z (T.table.op j p (slotUnit a) (slotUnit b)) =
      T.table.op j (modeLift ((cartesianTable d).pull (U.xyz z)) p)
        (U.slots z (slotUnit a)) (U.slots z (slotUnit b)) := by
  apply output_ext
  intro k
  have e := entire_real_axis (U.output (T.table.op j p (slotUnit a) (slotUnit b)) k)
    (T.analytic j k (U.input (slotUnit a)) (U.input (slotUnit b))
      (modeInput_analytic p U.position))
  refine congrFun (e ?_) z
  intro t
  rw [U.realTurn]
  exact congrArg k ((h t).mode j p a b)

theorem PolynomialRows.parity (h : T.respects (LinearIsometryEquiv.refl ℝ Momentum) D K)
    (j : Fin T.n) (p : ModeInput d) (a b : Fin m) :
    D (T.table.op j p (slotUnit a) (slotUnit b)) =
      T.table.op j p (K (slotUnit a)) (K (slotUnit b)) := by
  have e : D.comp (T.atPair j (slotUnit a) (slotUnit b)) =
      T.atPair j (K (slotUnit a)) (K (slotUnit b)) :=
    sphereInput_ext fun ω => h.row j ω a b
  exact LinearMap.congr_fun e p

#print axioms XuGap.TensorCurve.continue_row
#print axioms XuGap.PolynomialRows.parity

end XuGap
