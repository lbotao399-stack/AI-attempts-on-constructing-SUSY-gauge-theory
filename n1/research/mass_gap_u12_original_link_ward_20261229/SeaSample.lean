import XuGap.SeaExperiment
import XuGap.SeaHistoryRead

/-!
# Measurable readings and marked legs of the experiment

Only the elementary rows, birth, and the test of a moving level
are required to be measurable. The normalized Pfaffian, the cutoff
word and all independent marked sums follow from these premises.
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.Measured.Window
namespace XuGap.Measured.Sea

variable {n : ℕ} [NeZero n] {I Ω : Type} [MeasurableSpace Ω] (S : Experiment n I Ω)

structure Experiment.Regular : Prop where
  shifted : ∀ i, Measurable (S.r i)
  comparison : ∀ i, Measurable (S.t i)
  incident : ∀ i, Measurable (S.f i)
  birth : ∀ i j, Measurable (S.b i j)
  test : ∀ i j (x : S.D.live S.β → ℝ), Measurable x →
    Measurable (fun z => S.w i j z.val (x z))

theorem Experiment.show_live (S : Experiment n I Ω) (z : S.D.live S.β) :
    S.showAt z.val = S.screen z.val (S.D.grid S.β z) := by
  unfold History.grid supportGrid History.pull
  exact S.show_eq z.val z.property

theorem Experiment.on_grid_eq (S : Experiment n I Ω) (U : Ω)
    (H : Heights (square (S.D.link U))) (e : S.showAt U = S.screen U H) (i j : I) :
    S.removed U i j = ∑ x ∈ H.points, S.w i j U x *
        marked (S.D.link U) H (S.r i U) (S.r j U) S.m (S.fine i j) x := by
  unfold Experiment.removed
  rw [e]
  rfl

theorem Experiment.removed_live (S : Experiment n I Ω) (i j : I) :
    (fun z : S.D.live S.β => S.removed z.val i j) =
      fun z : S.D.live S.β => ∑ x ∈ (S.D.grid S.β z).points, S.w i j z.val x *
        marked (S.D.link z.val) (S.D.grid S.β z) (S.r i z.val) (S.r j z.val)
          S.m (S.fine i j) x := by
  funext z
  exact S.on_grid_eq z.val (S.D.grid S.β z) (S.show_live z) i j


theorem Experiment.on_grid_leg (S : Experiment n I Ω) (U : Ω)
    (H : Heights (square (S.D.link U))) (e : S.showAt U = S.screen U H) (i j : I) :
    leg (S.showAt U) i j = ∑ x ∈ H.points, ‖S.w i j U x *
        marked (S.D.link U) H (S.r i U) (S.r j U) S.m (S.fine i j) x‖ := by
  rw [e]
  rfl

theorem Experiment.leg_live (S : Experiment n I Ω) (i j : I) :
    (fun z : S.D.live S.β => leg (S.showAt z.val) i j) =
      fun z : S.D.live S.β => ∑ x ∈ (S.D.grid S.β z).points, ‖S.w i j z.val x *
        marked (S.D.link z.val) (S.D.grid S.β z) (S.r i z.val) (S.r j z.val)
          S.m (S.fine i j) x‖ := by
  funext z
  exact S.on_grid_leg z.val (S.D.grid S.β z) (S.show_live z) i j

variable {S} (h : S.Regular)
include h

theorem Experiment.Regular.rest_meas (i j : I) :
    Measurable (fun U => S.rest U i j) := by
  simp only [Experiment.rest,contacts,chargePair]
  have hc : Measurable (fun _ : Ω => charge (n := n)) := measurable_const
  exact ((dot_meas (row_meas (h.shifted j) hc) (h.incident i)).add
    (dot_meas (row_meas (h.incident j) hc) (h.shifted i))).add (h.birth i j)

theorem Experiment.Regular.line_meas (i j : I) :
    AEMeasurable (fun U => S.lineAt U i j) S.μ := by
  apply S.D.extend S.β S.even S.m
  have hr (k : I) : Measurable (fun u : S.D.live S.β => S.r k u.val) :=
    (h.shifted k).comp measurable_subtype_coe
  have hb : Measurable (fun u : S.D.live S.β => S.rest u.val i j) :=
    (h.rest_meas i j).comp measurable_subtype_coe
  simp only [Experiment.lineAt,uncut,inverseRow,← Matrix.dotProduct_mulVec,← Matrix.mulVec_mulVec]
  exact (dot_meas (hr i) (column_meas (S.D.inverse_meas S.β S.pos)
    (dual_meas (hr j)))).add hb

theorem Experiment.Regular.removed_meas (i j : I) :
    AEMeasurable (fun U => S.removed U i j) S.μ := by
  refine S.D.extend S.β S.even S.m (fun U => S.removed U i j) ?_
  rw [S.removed_live i j]
  exact S.D.observe (E := ℂ) S.β S.pos (S.r i) (S.r j) (h.shifted i) (h.shifted j)
    (S.fine i j) (fun U x z => S.w i j U x * z)
    (fun x _ hx hz => (h.test i j x hx).mul hz) (fun _ _ => mul_zero _)

theorem Experiment.Regular.leg_meas (i j : I) :
    AEMeasurable (fun U => leg (S.showAt U) i j) S.μ := by
  refine S.D.extend S.β S.even S.m (fun U => leg (S.showAt U) i j) ?_
  rw [S.leg_live i j]
  exact S.D.observe (E := ℝ) S.β S.pos (S.r i) (S.r j) (h.shifted i) (h.shifted j)
    (S.fine i j) (fun U x z => ‖S.w i j U x * z‖)
    (fun x _ hx hz => ((h.test i j x hx).mul hz).norm)
    (fun _ _ => by simp only [mul_zero,norm_zero])

theorem Experiment.Regular.full_meas (l : List I) :
    AEMeasurable (fun U => (S.draw U).full l) S.μ := by
  simp only [S.keep_full]
  exact pairs_meas S.lineAt h.line_meas l

theorem Experiment.Regular.low_meas (l : List I) :
    AEMeasurable (fun U => (S.draw U).low (S.showAt U) l) S.μ := by
  simp only [S.keep_low]
  exact pairs_meas (fun U i j => S.lineAt U i j - S.removed U i j)
    (fun i j => (h.line_meas i j).sub (h.removed_meas i j)) l

theorem Experiment.Regular.residual_meas (l : List I) :
    AEStronglyMeasurable (remainder S.draw S.showAt l) S.μ :=
  ((h.low_meas l).sub (h.full_meas l)).aestronglyMeasurable

theorem Experiment.Regular.high_meas (l : List I) {r : ℕ} (p : Fin r → I × I) :
    AEStronglyMeasurable
      (fun U => heights (S.showAt U) p ((S.draw U).low (S.showAt U) l)) S.μ :=
  (heights_meas S.showAt p _ h.leg_meas (h.low_meas l)).aestronglyMeasurable

#print axioms XuGap.Measured.Sea.Experiment.Regular
#print axioms XuGap.Measured.Sea.Experiment.show_live
#print axioms XuGap.Measured.Sea.Experiment.on_grid_eq
#print axioms XuGap.Measured.Sea.Experiment.removed_live
#print axioms XuGap.Measured.Sea.Experiment.on_grid_leg
#print axioms XuGap.Measured.Sea.Experiment.leg_live
#print axioms XuGap.Measured.Sea.Experiment.Regular.rest_meas
#print axioms XuGap.Measured.Sea.Experiment.Regular.line_meas
#print axioms XuGap.Measured.Sea.Experiment.Regular.removed_meas
#print axioms XuGap.Measured.Sea.Experiment.Regular.leg_meas
#print axioms XuGap.Measured.Sea.Experiment.Regular.full_meas
#print axioms XuGap.Measured.Sea.Experiment.Regular.low_meas
#print axioms XuGap.Measured.Sea.Experiment.Regular.residual_meas
#print axioms XuGap.Measured.Sea.Experiment.Regular.high_meas

end XuGap.Measured.Sea
