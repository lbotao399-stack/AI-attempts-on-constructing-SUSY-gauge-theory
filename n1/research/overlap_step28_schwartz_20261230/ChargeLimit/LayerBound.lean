import ChargeLimit.LayerJet

/-! The same majorant controls the second and fourth variations, at their distinct volume scales. -/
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

lemma drop_two {C D n : ℝ} (hc : 0 ≤ C) (hn : 0 < n)
    (hs : n ≤ a) (he : C*a^4 ≤ D * n^4 * B) :
    C*a^2 ≤ D * n^2 * B := by
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hn)
  calc
    C*a^2*n^2 ≤ C*a^2*a^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn.le hs 2)
      (mul_nonneg hc (sq_nonneg _))
    _ = C*a^4 := by ring
    _ ≤ _ := he.trans_eq (by ring)

lemma PhaseBound.layer_second (h : PhaseBound K) (b : CutBound c M) (T : Setup c)
    (hb : 0 ≤ β) (hu : ‖u‖ ≤ 1) (hy : ‖Y‖ ≤ 1) :
    |hessian (layer β c u) 0 Y Y| ≤
      (jetFactor K M * area N^2) * (density (potential β) u *
        cover K β T.a (centeredScore β Y) u) := by
  have hp := h.pos
  have hm := b.pos
  have ht := segment (N:=N) (t:=0) hp (by simpa using (reach_pos hp T.pos).le)
  have hh := h.jet b T hb hu hy ht
  have hv := hh.norm 2 (by decide)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,layerRay_second T.profile.valid,Real.norm_eq_abs] at hv
  have hf := scale_floor hb (centeredScore β Y) u
  have hq := hf.trans (jet_ge T.a β _ _)
  have hr := h.one.trans (le_add_of_nonneg_right hm.le)
  have he := hq.trans (le_mul_of_one_le_left ((area_pos N).le.trans hq) hr)
  exact hv.trans (drop_two hh.a (area_pos N) he
    (fourth_scale hp hb T.a M (centeredScore β Y) u))

lemma PhaseBound.layer_fourth (h : PhaseBound K) (b : CutBound c M) (T : Setup c)
    (hb : 0 ≤ β) (hu : ‖u‖ ≤ 1) (hy : ‖Y‖ ≤ 1) (ht : Segment K T.a N t) :
    |iteratedDeriv 4 (layerRay β c Y u) t| ≤
      (jetFactor K M * area N^4) * (density (potential β) u *
        cover K β T.a (centeredScore β Y) u) := by
  have hv := (h.jet b T hb hu hy ht).norm 4 le_rfl
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs] at hv
  exact hv.trans (fourth_scale h.pos hb T.a M (centeredScore β Y) u)

theorem PhaseBound.taylor (h : PhaseBound K) (b : CutBound c M) (T : Setup c)
    (hb : 0 ≤ β) (hu : ‖u‖ ≤ 1) (hy : ‖Y‖ ≤ 1) (ht : Segment K T.a N t) :
    |layer β c u (t • Y) + layer β c u (-(t • Y)) - 2*layer β c u 0 -
      hessian (layer β c u) 0 Y Y * t^2| ≤
      (jetFactor K M * area N^4 * t^4) * (density (potential β) u *
        cover K β T.a (centeredScore β Y) u) := by
  have hh := fourth_symmetric (t:=t) (layerRay_smooth T.profile.valid β Y u)
    (fun _ hs => h.layer_fourth b T hb hu hy (ht.mono h.pos hs))
  rw [layerRay_second T.profile.valid] at hh
  simp only [layerRay,neg_smul,zero_smul] at hh
  have hp := (abs_nonneg _).trans hh
  linarith only [hh,hp]

end ChargeLimit.BoxLaw
