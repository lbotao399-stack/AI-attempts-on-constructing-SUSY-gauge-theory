import ChargeLimit.FringeRetain
import ChargeLimit.FringeRelative

/-! The full mixed second derivatives differ only by the signed contribution from excursions beyond the plateau. -/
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

lemma Plateau.relative (h : Plateau a c) (hu : ‖u‖ < a) (β : ℝ) (Y Z : Chart.Field N) :
    relativeH β (marked β c) Y Z u = relativeH β (boltz (energy β)) Y Z u := by
  have he := h.agreement ((embed_norm u).trans_lt hu) β
  rw [relativeH,relativeH,hessian,he.fderiv.fderiv_eq]
  rfl

theorem Setup.ref_second (T : Setup c) (m : Tiles c M) (hb : 1 ≤ β) (Y Z : Chart.Field N) :
    |hessian (partition T.r β) 0 Y Z / partition T.r β (0:Chart.Field N)| ≤ hcap M β Y Z := by
  have R := T.region hb
  have hp := R.valid N
  have he := R.dominated (R.relative hp Y Z)
    (G:=fun _ => hcap M β Y Z) (fun _ _ => continuousAt_const)
    (fun _ hu => (m.relative hb (T.fit.embed hu) Y Z).1)
  rw [R.const] at he
  exact (congrArg abs (R.average_hessian hp Y Z)).le.trans he

theorem Setup.tail_second (T : Setup c) (m : Tiles c M) (hb : 1 ≤ β) (Y Z : Chart.Field N) :
    |hessian (confined T.r β c) 0 Y Z / partition T.r β (0:Chart.Field N) -
      hessian (partition T.r β) 0 Y Z / partition T.r β (0:Chart.Field N)| ≤
      2 * hcap M β Y Z * risk N β T.a := by
  have R := T.region hb
  have hp := R.valid N
  have hq := marked_valid T.profile.valid T.fit.le_one β N
  have hf := R.relative hq Y Z
  have hg := R.relative hp Y Z
  have he := R.excursion T.pos (hf.sub hg) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (hcap_nn M β Y Z)) (fun u hu => ?_) (fun u _ hh => ?_)
  · rw [R.sub hf hg,← R.average_hessian hp,← R.average_hessian hq] at he
    exact he
  · obtain ⟨h1,h2⟩ := m.relative hb (T.fit.embed hu) Y Z
    exact (abs_sub _ _).trans ((add_le_add h2 h1).trans_eq (two_mul _).symm)
  · exact sub_eq_zero.mpr (Plateau.relative T.plateau hh β Y Z)

end ChargeLimit.BoxLaw
