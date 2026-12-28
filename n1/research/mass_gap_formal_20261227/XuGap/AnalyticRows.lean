import XuGap.RotatedRows
import XuGap.HarmonicPath

/-!
# Scalar tests of a tensor table along a complex spin curve

No topology on all point fields is used. The input coordinates are
finite and ordinary holomorphy on the output is tested algebraically.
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

variable (T)

theorem PolynomialRows.tested (j : Fin T.n) (p : ModeInput d) (k : V →ₗ[ℂ] ℂ)
    (x y : SlotSpace m) :
    k (T.table.op j p x y) = ∑ a, ∑ b, x a * (y b * (k.comp
      (T.atPair j (slotUnit a) (slotUnit b))) p) := by
  rw [slotPairs_self]
  simp only [slotPairs,map_sum,map_smul,smul_eq_mul]
  rfl

theorem PolynomialRows.analytic (j : Fin T.n) (k : V →ₗ[ℂ] ℂ)
    {x y : ℂ → SlotSpace m} {p : ℂ → ModeInput d}
    (hx : ∀ i, Differentiable ℂ (fun z => x z i))
    (hy : ∀ i, Differentiable ℂ (fun z => y z i)) (hp : Differentiable ℂ p) :
    Differentiable ℂ (fun z => k (T.table.op j (p z) (x z) (y z))) := by
  simp_rw [T.tested j]
  refine Differentiable.sum (fun a _ => Differentiable.sum fun b _ =>
    (hx a).mul ((hy b).mul ?_))
  let F := k.comp (T.atPair j (slotUnit a) (slotUnit b))
  exact F.toContinuousLinearMap.differentiable.comp hp

theorem modeInput_analytic {M : ℂ → CartMatrix} (p : ModeInput d)
    (h : ∀ j k, Differentiable ℂ (fun z => M z j k)) :
    Differentiable ℂ (fun z => modeLift ((cartesianTable d).pull (M z)) p) :=
  (differentiable_const p.1).prodMk ((cartesianTable d).pull_entire h p.2)

#print axioms XuGap.PolynomialRows.tested
#print axioms XuGap.PolynomialRows.analytic
#print axioms XuGap.modeInput_analytic

end XuGap
