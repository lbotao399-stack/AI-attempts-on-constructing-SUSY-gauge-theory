import LocalBounds.RightMoves
import LocalBounds.OddLocal

/-!
# Translate both entries of a local polynomial and its adjoint
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose
open Continuum
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 4500

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {S Λ : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : PointFamily m Λ} {w : Momentum} {r : ℝ}
    {n : ℕ} {M : ℝ} {W : ℕ → Ops D}
local notation "OpH" => H →L[ℂ] H

variable (g : Generators m) (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)

variable {O O' : Set Spacetime} {p p' : Bool} {A B : Ops D}

variable {b : ContDiffBump (0:ℝ)} {a c : Λ} {x y : Spacetime} {R : ℝ}
    {L : Spatial →L[ℝ] Spacetime}

omit [CompleteSpace H] in
theorem Compose.pull_adjoint (U : D ≃ₗᵢ[ℂ] D) (A : Ops D) :
    (pullOp U A).dagger = pullOp U A.dagger := by
  apply Subtype.ext
  apply (pullOp U A).pair.unique
  intro u v
  rw [← inner_conj_symm,pull_form,inner_conj_symm,A.pair]
  exact (pull_form U A.dagger u v).symm

omit [CompleteSpace H] in
theorem Compose.pull_mul (U : D ≃ₗᵢ[ℂ] D) (A B : Ops D) :
    pullOp U (A*B) = pullOp U A * pullOp U B := by
  apply Subtype.ext
  apply LinearMap.ext
  intro u
  change U.symm (A.act (B.act (U u))) = U.symm (A.act (U (U.symm (B.act (U u)))))
  rw [U.apply_symm_apply]

theorem Compose.shift_line (P : Point s) (f : TimeTest) (x y : Spacetime) :
    translateOp m y (lineOperator g pos P f x) = lineOperator g pos P f (x+y) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  change ⟪u,(translateOp m y (lineOperator g pos P f x)).act v⟫_ℂ = _
  rw [translate_form]
  change ⟪m.move y u,(Temporal.atPoint g pos P x).smear f (m.move y v)⟫_ℂ =
    ⟪u,(Temporal.atPoint g pos P (x+y)).smear f v⟫_ℂ
  have h (w : D) : m.move x (m.move y w) = m.move (x+y) w := by
    apply Subtype.ext
    change (m.U x * m.U y) w = m.U (x+y) w
    rw [← m.add]
  rw [← time_inner_translate,← time_inner_translate,h,h]

theorem Compose.shift_poly (ha : LinePoly F g pos O p A) (y : Spacetime)
    (h : ∀ z ∈ O, z+y ∈ O') : LinePoly F g pos O' p (translateOp m y A) := by
  let U := (coreIso (translation_bands m y)).symm
  induction ha with
  | read a x f inside =>
    rw [shift_line]
    refine .read _ _ _ fun t ht => ?_
    rw [add_right_comm]
    exact h _ (inside t ht)
  | zero a =>
    have eq : translateOp m y (0:Ops D) = 0 := by
      apply Subtype.ext
      apply LinearMap.ext
      intro u
      exact map_zero U.symm
    rw [eq]
    exact .zero _
  | @add _ A B _ _ a b =>
    have eq : translateOp m y (A+B) = translateOp m y A + translateOp m y B := by
      apply Subtype.ext
      apply LinearMap.ext
      intro u
      exact map_add U.symm (A.act (U u)) (B.act (U u))
    rw [eq]
    exact .add a b
  | @scale c _ A _ a =>
    have eq : translateOp m y (c • A) = c • translateOp m y A := by
      apply Subtype.ext
      apply LinearMap.ext
      intro u
      exact map_smul U.symm c (A.act (U u))
    rw [eq]
    exact .scale _ a
  | @prod _ _ A B _ _ a b =>
    rw [show translateOp m y (A*B) = translateOp m y A * translateOp m y B from pull_mul U A B]
    exact .prod a b

theorem Compose.shift_diamond (ha : LinePoly F g pos (diamond 0 R) p A) (y : Spacetime) :
    LinePoly F g pos (diamond y R) p (translateOp m y A) := by
  refine shift_poly g pos ha y fun z hz => ?_
  change |(z+y) 0 - y 0| + ‖space (z+y) - space y‖ < R
  simpa only [diamond,Set.mem_setOf_eq,Pi.add_apply,map_add,add_sub_cancel_right,
    map_zero,Pi.zero_apply,sub_zero] using hz

#print axioms XuGap.Compose.pull_adjoint
#print axioms XuGap.Compose.pull_mul
#print axioms XuGap.Compose.shift_line
#print axioms XuGap.Compose.shift_poly
#print axioms XuGap.Compose.shift_diamond
end XuGap
