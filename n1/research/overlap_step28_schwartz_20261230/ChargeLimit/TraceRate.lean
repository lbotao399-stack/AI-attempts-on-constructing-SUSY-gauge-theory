import ChargeLimit.TraceSection
import ChargeLimit.TraceBall

/-! Quantitative agreement with the normalized density and the classical-subtracted finite-amplitude slope. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator
namespace ChargeLimit.BoxLaw

open Chart (Index Bounds hessian action here read slot line)
open FreeHessian (I idx)
open LocalResponse (steps Damped Core Coarse cross lift)
open Force (Face faces visits)
open Brascamp.Mesh (Lower Potential Regular Smooth mean covariance cost Centered)
variable {N : ℕ+} {c : SU2 → ℝ} {β r a b t s κ p q K M : ℝ}
variable {i j : I N} {x y z : Index N} {X Y Z : Chart.Field N} {f : Face N}
variable {u v w : Flat N} {W : Chart.Field N} {δ : ℝ}
variable {L : Bounds c} {F G : Flat N → ℝ} {C : ℝ}
open Chart (Box)
open FreeHessian (readL)
open Laplace.Probe (diff)
open FreeHessian (stars)
open Brascamp.Mesh (partialAt)
variable {d e : Coarse N}
variable {c' : SU2 → ℝ} {T : Setup c'} {η : ℝ}
open Brascamp.Mesh (domain density total moment)
open Laplace.Probe (turns Spins)
variable {P Q : Chart.Field N → ℝ}
open Laplace.Probe (Jet)
variable {B D : ℝ}
open Brascamp.Mesh (measurable_domain mean_mono mean_scale mean_const)
open Laplace.Probe (residual residual_smooth residual_vanishes)
variable {m : ℕ}
open Chart (Fiber Free seed sq)
variable {A : Tree.Links N} {j₀ : Fin 3}
open Laplace.Probe (normalized normMass lnRate ln_eq)
open Fluctuation (rateShift shift)

lemma cancel_fourth {x y : ℝ} (ht : t ≠ 0) (he : |x-y*t^2| ≤ B*t^4) :
    |x/t^2-y| ≤ B*t^2 := by
  have hp := sq_pos_of_ne_zero ht
  rw [div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm (t^2) y]
  exact he.trans_eq (by ring)

structure SmallProbe (A : Tree.Links N) : Prop where
  color : Polarized A
  unit : ‖A‖ ≤ 1
  mass : Forest.mass A ≤ area N^2

theorem Setup.rate_control (T : Setup c) :
    ∃ C δ B : ℝ, 0 < C ∧ 0 < δ ∧ 0 < B ∧
    ∀ {N : ℕ+} {β : ℝ}, Band C N β → 1 ≤ β ∧
    ∀ {A : Tree.Links N} {t : ℝ}, SmallProbe A → t ≠ 0 → |t| * BoxLaw.area N ≤ δ →
      1/2 ≤ normalized β c (Tree.lift A t) ∧
      |rateShift β c (Tree.lift A) t - leading T.r β c A| ≤ B * BoxLaw.area N^4 * t^2 := by
  obtain ⟨C,δ,B,hC,hδ,hB,h⟩ := T.along
  obtain ⟨a,ha,hg⟩ := T.normalized_ray
  refine ⟨C,min δ a,B,hC,lt_min hδ ha,hB,?_⟩
  intro N β hb
  obtain ⟨hp,he⟩ := h hb
  refine ⟨hp,?_⟩
  intro A t hu ht hs
  obtain ⟨hc,hd⟩ := le_min_iff.mp hs
  obtain ⟨hf,hh⟩ := he hu.color hu.unit ht hc
  have hn := hg hp hu.mass hd
  have hy := hf.trans_eq hn.symm
  have hl : lnRate β c (Tree.lift A t) t = rateShift β c (Tree.lift A) t :=
    ln_eq (zero_lt_one.trans_le hp) T.profile.valid t (by linarith only [hy])
  refine ⟨hy,?_⟩
  rw [← hl,lnRate,hn]
  exact cancel_fourth ht hh

end ChargeLimit.BoxLaw
