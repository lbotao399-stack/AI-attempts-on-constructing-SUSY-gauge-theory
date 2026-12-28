import LocalBounds.LinePoly
import LocalBounds.FinalFields
import LocalBounds.Variation

/-!
The raw real-charge identities give operator identities after
one-dimensional smearing, on the same smooth-vector domain.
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

variable {q : Charges g F.grade} {a : Λ}


theorem Compose.line_grade (F : PointFamily m Λ) (a : Λ) (x : Spacetime) (f : TimeTest) :
    let A := lineOperator g pos (F.point a) f x
    A * F.grade.parityOp = sign (F.parity a) • (F.grade.parityOp * A) := by
  let A := (Chart.line x).smear g pos (F.point a) f
  have hg : F.grade.core * A = sign (F.parity a) • (A * F.grade.core) := by
    apply LinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro u
    change ⟪u,F.grade.core (A v)⟫_ℂ = ⟪u,sign (F.parity a) • A (F.grade.core v)⟫_ℂ
    have h : ⟪u,F.grade.core (A v)⟫_ℂ = ⟪F.grade.core u,A v⟫_ℂ := by
      have e := ContinuousLinearMap.adjoint_inner_right F.grade.Γ (u:H) (A v:H)
      rw [F.grade.self] at e
      exact e
    rw [h,inner_smul_right]
    unfold A
    rw [Chart.weak,Chart.weak,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    rw [F.move_grade,F.grade_regular,F.move_grade,mul_left_comm]
  apply Subtype.ext
  change A * F.grade.core = sign (F.parity a) • (F.grade.core * A)
  rw [hg,smul_smul]
  cases F.parity a <;> simp [sign]

theorem Compose.real_odd (q : Charges g F.grade) (z w : ℂ) :
    F.grade.parityOp * q.realOp z w = -(q.realOp z w * F.grade.parityOp) := by
  let T := LinearMap.mul ℂ (Ops D)
  let L := T F.grade.parityOp + T.flip F.grade.parityOp
  have h (i : Fin 2) : L (q.Q i) = 0 := q.odd i
  have k (i : Fin 2) : L (q.Q i).dagger = 0 := q.bar_odd i
  have e : F.grade.parityOp * q.realOp z w + q.realOp z w * F.grade.parityOp = 0 := by
    change L ((z • q.Q 0 + w • q.Q 1) +
      (conj z • (q.Q 0).dagger + conj w • (q.Q 1).dagger)) = 0
    simp only [map_add,map_smul,h,k,smul_zero,add_zero]
  have aux (A B : Ops D) (h : A+B=0) : A = -B := by
    calc
      A = A+B-B := (add_sub_cancel_right _ _).symm
      _ = -B := by rw [h]; exact zero_sub B
  exact aux _ _ e

theorem Compose.line_charge (h : rawVariations F q) (a : Λ) (z w : ℂ) :
    ∃ b, ∀ (x : Spacetime) (f : TimeTest),
      let A := lineOperator g pos (F.point a) f x
      lineOperator g pos (F.point b) f x =
        q.realOp z w * A - sign (F.parity a) • (A * q.realOp z w) := by
  obtain ⟨b,hb⟩ := h a z w
  have hr (u v : D) :
      (F.point b).regular.form u v =
        (F.point a).regular.form (D3.realCharge q.physical z w u) v -
        sign (F.parity a) * (F.point a).regular.form u (D3.realCharge q.physical z w v) := by
    refine tendsto_nhds_unique ((F.point b).partial_limit u v)
      ((((F.point a).partial_limit (D3.realCharge q.physical z w u) v).sub
        (((F.point a).partial_limit u (D3.realCharge q.physical z w v)).const_mul
          (sign (F.parity a)))).congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [truncation_charge q z w hn,hb]
  refine ⟨b,fun x f => ?_⟩
  apply Subtype.ext
  let L := (Chart.line x).smear g pos (F.point a) f
  change (Chart.line x).smear g pos (F.point b) f = D3.realCharge q.physical z w * L -
    sign (F.parity a) • (L * D3.realCharge q.physical z w)
  unfold L
  apply LinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  have hi := (Chart.line x).weak_integrable m (F.point a) f
  rw [LinearMap.sub_apply,Module.End.mul_apply,LinearMap.smul_apply,Module.End.mul_apply,
    inner_sub_right,inner_smul_right,← D3.charge_sym q.physical z w,
    Chart.weak,Chart.weak,Chart.weak,← integral_const_mul,← integral_sub (hi _ _)
      ((hi u _).const_mul (sign (F.parity a)))]
  apply integral_congr_ae
  filter_upwards with t
  rw [hr,q.real_motion,q.real_motion,mul_sub,mul_left_comm _ (sign _)]

#print axioms XuGap.Compose.line_grade
#print axioms XuGap.Compose.real_odd
#print axioms XuGap.Compose.line_charge
end XuGap
