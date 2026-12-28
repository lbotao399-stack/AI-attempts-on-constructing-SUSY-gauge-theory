import LocalBounds.TimeLocal
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# From spacetime locality to locality on timelike lines

First fix the second operator. The continuous matrix coefficients of
the first point form, paired against its two placements, agree on an
open set by testing with arbitrary compactly supported smooth real
functions there. Integrating on a line therefore preserves the graded
identity. We repeat this in the other argument on the same core.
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

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    (g : Generators m) (pos : ∀ x : D, 0 ≤ (⟪x,s.energy x⟫_ℂ).re)
    (A : Point s) (f : TimeTest)
local notation "OpH" => H →L[ℂ] H

variable {S Λ : Type*} [AddCommGroup S] [Module ℝ S]
    (t : Tests S) (F : PointFamily m Λ)

theorem Compose.compact_detects {O : Set Spacetime} (ho : IsOpen O)
    {K : Spacetime → ℂ} (hc : Continuous K)
    (hz : ∀ h : t.compact, tsupport (t.val h) ⊆ O →
      ∫ x, (t.val h x : ℂ) * K x = 0) :
    ∀ x ∈ O, K x = 0 := by
  have ae : ∀ᵐ x ∂volume, x ∈ O → K x = 0 := by
    apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hc.continuousOn.locallyIntegrableOn ho.measurableSet)
    intro f hf hf' hO
    obtain ⟨h,hh⟩ := t.full f hf hf'
    let q : t.compact := ⟨h,show HasCompactSupport (t.val h) from hh.symm ▸ hf'⟩
    have eq : t.val q = f := hh
    have ht := hz q (by rw [eq]; exact hO)
    simpa only [eq,Complex.real_smul] using ht
  intro x hx
  by_contra hne
  let V := O ∩ {y | K y ≠ 0}
  have op : IsOpen V := ho.inter (isOpen_ne_fun hc continuous_const)
  have pos : 0 < volume V := op.measure_pos volume ⟨x,hx,hne⟩
  have hnull : volume {y | ¬(y ∈ O → K y = 0)} = 0 := ae_iff.mp ae
  apply pos.ne'
  refine measure_mono_null ?_ hnull
  exact fun y hy heq => hy.2 (heq hy.1)

theorem Compose.to_time_line {B : Module.End ℂ D} {O : Set Spacetime} (ho : IsOpen O)
    (adjoint : ∃ C, CoreAdjoint B C) (c : ℂ)
    (comm : ∀ h : t.compact, tsupport (t.val h) ⊆ O →
      Chart.spacetime.smear g pos A (t.schwartz h) * B =
        c • (B * Chart.spacetime.smear g pos A (t.schwartz h)))
    (x : Spacetime) (inside : ∀ r, f r ≠ 0 → x + r • basis 0 ∈ O) :
    (Temporal.atPoint g pos A x).smear f * B = c • (B * (Temporal.atPoint g pos A x).smear f) := by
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
  change ⟪u,(Chart.line x).smear g pos A f (B v)⟫_ℂ =
    c * ⟪C u,(Chart.line x).smear g pos A f v⟫_ℂ
  rw [Chart.weak,Chart.weak,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with r
  by_cases hr : f r = 0
  · simp [hr]
  change f r * L (x + r • basis 0) = c * (f r * R (x + r • basis 0))
  rw [sub_eq_zero.mp (eq _ (inside r hr)),mul_left_comm]

theorem Compose.time_line_local (loc : F.Local g pos t) {O W : Set Spacetime}
    (ho : IsOpen O) (hw : IsOpen W) (sep : Apart O W) (a b : Λ) (x y : Spacetime)
    (p q : TimeTest) (hp : ∀ r, p r ≠ 0 → x + r • basis 0 ∈ O)
    (hq : ∀ r, q r ≠ 0 → y + r • basis 0 ∈ W) :
    (Temporal.atPoint g pos (F.point a) x).smear p *
      (Temporal.atPoint g pos (F.point b) y).smear q =
    gradePhase (F.parity a) (F.parity b) •
      ((Temporal.atPoint g pos (F.point b) y).smear q *
        (Temporal.atPoint g pos (F.point a) x).smear p) := by
  let c := gradePhase (F.parity a) (F.parity b)
  have flip {U V : Module.End ℂ D} (h : U * V = c • (V * U)) :
      V * U = c • (U * V) := by
    have hc : c * c = 1 := by
      simp only [c,gradePhase]
      split <;> simp
    rw [h,smul_smul,hc,one_smul]
  apply to_time_line g pos _ p t ho (time_core_pair g pos _ _ _) c _ x hp
  intro h hs
  apply flip
  apply to_time_line g pos _ q t hw
    ⟨_,Chart.pair Chart.spacetime g pos (F.conjugate a) (t.schwartz h)⟩ c _ y hq
  intro k ks
  exact flip ((F.build g pos t loc).local_comm a b h k
    (fun u hu v hv => sep u (hs hu) v (ks hv)))

#print axioms XuGap.Compose.compact_detects
#print axioms XuGap.Compose.to_time_line
#print axioms XuGap.Compose.time_line_local
end XuGap
