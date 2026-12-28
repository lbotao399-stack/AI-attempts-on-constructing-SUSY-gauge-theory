import LocalBounds.LinePoly
import LocalBounds.WordStrong

/-!
Two odd time-line polynomials have opposite vacuum pairings after
a spacelike separation of their full localization regions. The signs
come from the actual adjacent crossings on the common smooth core.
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
    {g : Generators m} {S Λ : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : PointFamily m Λ} {w : Momentum} {r : ℝ}
    {n : ℕ} {M : ℝ} {W : ℕ → Ops D}
local notation "OpH" => H →L[ℂ] H

variable (g : Generators m) (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)

variable {O O' : Set Spacetime} {p p' : Bool} {A B : Ops D}


omit [CompleteSpace H] in
theorem Compose.phase_reverse (h : A * B = gradePhase p p' • (B * A)) :
    B * A = gradePhase p' p • (A * B) := by
  rw [h,smul_smul,show gradePhase p' p * gradePhase p p' = 1 by
    cases p <;> cases p' <;> simp [gradePhase],one_smul]

theorem Compose.poly_cross (hb : LinePoly F g pos O p' B)
    (gen : ∀ a x (f : TimeTest), (∀ u, f u ≠ 0 → x + u • basis 0 ∈ O) →
      A * lineOperator g pos (F.point a) f x =
        gradePhase p (F.parity a) • (lineOperator g pos (F.point a) f x * A)) :
    A * B = gradePhase p p' • (B * A) := by
  induction hb with
  | read a x f hi => exact gen a x f hi
  | zero _ => rw [mul_zero,zero_mul,smul_zero]
  | add _ _ hx hy => rw [mul_add,add_mul,hx,hy,smul_add]
  | scale c _ hx => rw [mul_smul_comm,hx,smul_mul_assoc,smul_comm]
  | @prod i k U V _ _ hx hy =>
    have phase : gradePhase p (xor i k) = gradePhase p i * gradePhase p k := by
      cases p <;> cases i <;> cases k <;> simp [gradePhase]
    rw [← mul_assoc,hx,smul_mul_assoc,mul_assoc,hy,mul_smul_comm,smul_smul,phase,mul_assoc]

theorem Compose.poly_local (loc : F.Local g pos t)
    (ho : IsOpen O) (ho' : IsOpen O') (sep : Apart O O')
    (ha : LinePoly F g pos O p A) (hb : LinePoly F g pos O' p' B) :
    A * B = gradePhase p p' • (B * A) := by
  refine poly_cross g pos hb ?_
  intro b y q hq
  apply phase_reverse
  refine poly_cross g pos ha ?_
  intro a x f hf
  apply phase_reverse
  exact Subtype.ext (time_line_local g pos t F loc ho ho' sep a b x y f q hf hq)

theorem Compose.poly_pair (loc : F.Local g pos t)
    (ho : IsOpen O) (ho' : IsOpen O') (sep : Apart O O')
    (ha : LinePoly F g pos O true A) (hb : LinePoly F g pos O' true B) :
    ⟪(vacPair s A).1,(vacPair s B).1⟫_ℂ +
    ⟪(vacPair s B).2,(vacPair s A).2⟫_ℂ = 0 := by
  have h := poly_local g pos loc ho ho' sep (poly_dagger g pos ha) hb
  have e : A.dagger.act (B.act s.Ω) = -(B.act (A.dagger.act s.Ω)) := by
    change (A.dagger * B).act s.Ω = _
    rw [h]
    exact neg_one_smul ℂ _
  change ⟪A.act s.Ω,B.act s.Ω⟫_ℂ + ⟪B.dagger.act s.Ω,A.dagger.act s.Ω⟫_ℂ = 0
  rw [A.pair,B.dagger.pair,B.involution,e,inner_neg_right,neg_add_cancel]

#print axioms XuGap.Compose.phase_reverse
#print axioms XuGap.Compose.poly_cross
#print axioms XuGap.Compose.poly_local
#print axioms XuGap.Compose.poly_pair
end XuGap
