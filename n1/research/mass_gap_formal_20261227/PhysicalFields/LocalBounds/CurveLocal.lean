import LocalBounds.ActualLocal

/-!
# A weak line read with any trajectory

Only the given adjointable operators are used. Compact spacetime tests
first imply equality of the ambient continuous form coefficients in the
open region, then the reading formula restricts this equality to a path.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose
open Continuum
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    (g : Generators m) (pos : ∀ x : D, 0 ≤ (⟪x,s.energy x⟫_ℂ).re)
    (A : Point s) (f : TimeTest)
local notation "OpH" => H →L[ℂ] H

variable {S Λ : Type*} [AddCommGroup S] [Module ℝ S]
    (t : Tests S) (F : PointFamily m Λ)


def Compose.curveRead (m : Motion s) (A : Point s) (f : TimeTest)
    (ξ : ℝ → Spacetime) (X : Ops D) : Prop :=
  ∀ u v : D, ⟪u,X.act v⟫_ℂ =
    ∫ r, f r * A.regular.form (m.move (ξ r) u) (m.move (ξ r) v)

theorem Compose.shift_curve {ξ : ℝ → Spacetime} {X : Ops D}
    (h : curveRead m A f ξ X) (x : Spacetime) :
    curveRead m A f (fun r => ξ r+x) (translateOp m x X) := by
  have k (y : Spacetime) (v : D) : m.move y (m.move x v) = m.move (y+x) v := by
    apply Subtype.ext
    change (m.U y * m.U x) v = m.U (y+x) v
    rw [m.add]
  intro u v
  rw [translate_form,h]
  simp_rw [k]

theorem Compose.to_curve {B : Module.End ℂ D} {O : Set Spacetime} (ho : IsOpen O)
    (adjoint : ∃ C, CoreAdjoint B C) (c : ℂ)
    (comm : ∀ h : t.compact, tsupport (t.val h) ⊆ O →
      Chart.spacetime.smear g pos A (t.schwartz h) * B =
        c • (B * Chart.spacetime.smear g pos A (t.schwartz h)))
    (ξ : ℝ → Spacetime) (X : Ops D) (weak : curveRead m A f ξ X)
    (inside : ∀ r, f r ≠ 0 → ξ r ∈ O) :
    X.act * B = c • (B * X.act) := by
  obtain ⟨C,hC⟩ := adjoint
  have adj (u v : D) : ⟪u,B v⟫_ℂ = ⟪C u,v⟫_ℂ := by
    rw [← inner_conj_symm,hC,inner_conj_symm]
  apply LinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  let L := fun z => A.regular.form (m.move z u) (m.move z (B v))
  let R := fun z => A.regular.form (m.move z (C u)) (m.move z v)
  have lc : Continuous L := A.regular_continuous m u (B v)
  have rc : Continuous R := A.regular_continuous m (C u) v
  have eq : ∀ z ∈ O, L z - c * R z = 0 := by
    apply compact_detects t ho (lc.sub (continuous_const.mul rc))
    intro h hs
    have hi : Integrable (fun z => (t.val h z : ℂ) * L z) :=
      Chart.spacetime.weak_integrable m A (t.schwartz h) u (B v)
    have hj : Integrable (fun z => (t.val h z : ℂ) * R z) :=
      Chart.spacetime.weak_integrable m A (t.schwartz h) (C u) v
    have out := congrArg (fun w : D => ⟪u,w⟫_ℂ) (DFunLike.congr_fun (comm h hs) v)
    dsimp only at out
    rw [Module.End.mul_apply,LinearMap.smul_apply,Module.End.mul_apply,
      inner_smul_right,adj,Chart.weak,Chart.weak] at out
    simp_rw [mul_sub,mul_left_comm (t.val h _ : ℂ) c]
    rw [integral_sub hi (hj.const_mul c),integral_const_mul,sub_eq_zero]
    exact out
  rw [Module.End.mul_apply,LinearMap.smul_apply,Module.End.mul_apply,inner_smul_right,adj]
  rw [weak,weak,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with r
  by_cases hr : f r = 0
  · simp [hr]
  change f r * L (ξ r) = c * (f r * R (ξ r))
  rw [sub_eq_zero.mp (eq _ (inside r hr)),mul_left_comm]

theorem Compose.curve_local (loc : F.Local g pos t) {O W : Set Spacetime}
    (ho : IsOpen O) (hw : IsOpen W) (sep : Apart O W) (a b : Λ)
    {p q : TimeTest} {ξ η : ℝ → Spacetime} {X Y : Ops D}
    (hx : curveRead m (F.point a) p ξ X) (hy : curveRead m (F.point b) q η Y)
    (hp : ∀ r, p r ≠ 0 → ξ r ∈ O) (hq : ∀ r, q r ≠ 0 → η r ∈ W) :
    X * Y = gradePhase (F.parity a) (F.parity b) • (Y * X) := by
  apply Subtype.ext
  change X.act * Y.act = gradePhase (F.parity a) (F.parity b) • (Y.act * X.act)
  let c := gradePhase (F.parity a) (F.parity b)
  have flip {U V : Module.End ℂ D} (h : U * V = c • (V * U)) :
      V * U = c • (U * V) := by
    have hc : c * c = 1 := by
      simp only [c,gradePhase]
      split <;> simp
    rw [h,smul_smul,hc,one_smul]
  apply to_curve g pos _ p t ho ⟨_,Y.pair⟩ c _ ξ X hx hp
  intro h hs
  apply flip
  apply to_curve g pos _ q t hw
    ⟨_,Chart.pair Chart.spacetime g pos (F.conjugate a) (t.schwartz h)⟩ c _ η Y hy hq
  intro k ks
  exact flip ((F.build g pos t loc).local_comm a b h k
    (fun u hu v hv => sep u (hs hu) v (ks hv)))

#print axioms XuGap.Compose.shift_curve
#print axioms XuGap.Compose.to_curve
#print axioms XuGap.Compose.curve_local
end XuGap
