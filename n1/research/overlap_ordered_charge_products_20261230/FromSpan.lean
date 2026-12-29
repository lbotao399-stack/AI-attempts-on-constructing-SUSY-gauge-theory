import ProductClaim
import LocalCore
import LocalDiamond
import ProfileFromTests

/-!
# Convert the independent single-field hypotheses and the algebraic span
-/
noncomputable section
open GoT
open scoped ContDiff InnerProductSpace
namespace LocalCharge
variable {T : Theory}
variable {p : ℝ} {R : ℕ → ℝ} {g : ℕ → Test}

theorem in_span {A} (a : A ∈ fieldWords T) : Polynomial T A := by
  unfold fieldWords at a
  induction a using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨l, hl, rfl⟩ := hu
    exact single_poly T l hl
  | zero =>
    intro I
    have e : constOp I (0 : Module.End ℂ T.U.smooth) = (0 : ℂ) • 1 := by
      rw [zero_smul]
      rfl
    rw [e]
    exact .scalar 0 .unit
  | add _ _ _ _ x y => exact fun I => .plus (x I) (y I)
  | smul c _ _ x => exact fun I => .scalar c (x I)

theorem from_single (d : SingleData T p R g) : Inputs T p R g := by
  have r : Rules T := ⟨d.field_bound,d.charge_vacuum,d.variation⟩
  have sched : Schedule p R := ⟨d.exponent,d.start,d.next⟩
  refine ⟨r, sched, d.support, ?_, ?_, d.vacuum, test_profile r sched d.tests, ?_⟩
  · obtain ⟨C,hC,hg⟩ := d.inside
    exact ⟨C,hC,fun n => (inside_iff _ _).mpr (hg n)⟩
  · obtain ⟨τ,hτ,hu⟩ := d.localize
    refine ⟨τ,hτ,?_⟩
    intro q n V u ρ cu iu margin
    have loc := sub_eq_iff_eq_add.mp (hu q n V u ρ cu ((inside_iff _ _).mp iu) margin)
    change localized T g q n * T.field V u =
      T.field (vary T q V) u + T.field (T.par V) u * localized T g q n at loc
    unfold error
    rw [sub_mul, mul_sub, loc, row_shift r q V u, add_sub_add_left_eq_sub]
  · exact d.global_bound

#print axioms LocalCharge.in_span
#print axioms LocalCharge.from_single
end LocalCharge
