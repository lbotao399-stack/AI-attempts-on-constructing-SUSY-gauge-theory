import ChargeLimit.FringeJet

/-! One common derivative bound from compactness in dimensions twelve and one. The cutoff costs no volume factor at order zero. -/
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

structure Tiles (c : SU2 → ℝ) (M : ℝ) : Prop where
  one : 1 ≤ M
  face : ∀ z : Box, ‖z‖ ≤ 1 → Jet cell z M 1
  cut : ∀ z : Box, ‖z‖ ≤ 1 → Jet (single c) z 1 M
  cos : ∀ s : ℝ, |s| ≤ 1 → Jet Real.cos s (Real.cos s) M

lemma single_smooth (hc : IsCutoff c) : ContDiff ℝ ∞ (single c) := by
  obtain ⟨g,hg,he⟩ := hc.smooth
  have ht : single c = fun z => g (2*(1-cell z)) := by
    funext z
    rw [single,he,cell,Force.energy,Force.tr]
    congr 1
    ring
  rw [ht]
  exact hg.comp (contDiff_const.mul (contDiff_const.sub smooth_cell))

theorem Profile.tiles (h : Profile η c) : ∃ M, Tiles c M := by
  obtain ⟨A,hA,ha⟩ := compact_jet smooth_cell
  obtain ⟨B,hB,hb⟩ := compact_jet (single_smooth h.valid)
  obtain ⟨C,hC,hc⟩ := compact_jet Real.contDiff_cos
  let M := A + B + 2*C
  have hm : 1 ≤ M := by unfold M; linarith
  refine ⟨M,hm,fun z hz => (ha z hz).mono (by unfold M; linarith) le_rfl,?_,?_⟩
  · intro z hz
    apply scale_jet (hb z hz) _ hm
    · unfold M
      linarith
    rw [single,abs_of_nonneg (h.valid.nonneg _)]
    exact h.cap _
  intro s hs
  have hd : 1/2 ≤ Real.cos s :=
    by nlinarith only [LocalHaar.cos_floor s,hs,sq_abs s,abs_nonneg s]
  apply scale_jet (hc s (by rwa [Real.norm_eq_abs])) _ hm
  · exact le_trans (show C ≤ 1/2 * M by unfold M; linarith)
      (mul_le_mul_of_nonneg_right hd (zero_le_one.trans hm))
  exact (abs_of_pos (LocalHaar.log_cos hs).1).le

lemma Tiles.pos (h : Tiles c M) : 0 < M := zero_lt_one.trans_le h.one

end ChargeLimit.BoxLaw
