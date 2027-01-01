import ChargeLimit.FringeTile
import ChargeLimit.FringeSize

/-! Assemble all plaquette jets by addition of energies and multiplication of unit-bounded cutoff factors. -/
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

lemma read_jet {g : Box → ℝ} (p : Face N) (h : Jet g (read p X) M a) :
    Jet (fun Z => g (read p Z)) X M a := by
  let U : Chart.Field N →L[ℝ] Box := (readL p).toContinuousLinearMap
  have he (Y : Chart.Field N) : read p Y = U Y := rfl
  rw [he] at h
  have hh := Jet.read (T:=U) (x:=X) (g:=g) (A:=M) (K:=a) (Laplace.Probe.read_small p) h
  simp only [Function.comp_def,← he] at hh
  exact hh

lemma Tiles.energy_sum (h : Tiles c M) (hx : ‖X‖ ≤ 1) :
    Jet wilson X (bulk N * M) 1 := by
  let g := fun (p : Face N) (Y : Chart.Field N) => cell (read p Y)
  have hh (p : Face N) : Jet (g p) X M 1 :=
    read_jet (X:=X) p (g:=cell) (h.face _ ((Chart.read_le p X).trans hx))
  have hs := Jet.sum (faces N) (u:=g) (w:=fun _ => M) fun p _ => hh p
  rw [Finset.sum_const,nsmul_eq_mul] at hs
  exact hs.mono (mul_le_mul_of_nonneg_right (bulk_faces N) h.pos.le) le_rfl

lemma Tiles.product (h : Tiles c M) (hx : ‖X‖ ≤ 1) :
    Jet (cutoff c) X 1 (bulk N * M) := by
  have hh (p : Face N) : Jet (piece c p) X 1 M :=
    read_jet (X:=X) p (g:=single c) (h.cut _ ((Chart.read_le p X).trans hx))
  have hs := Jet.prod (faces N) (u:=piece c) (w:=fun _ => 1) fun p _ => hh p
  rw [Finset.prod_const_one] at hs
  exact hs.mono le_rfl (mul_le_mul_of_nonneg_right (bulk_faces N) h.pos.le)

lemma Tiles.exp (h : Tiles c M) (hx : ‖X‖ ≤ 1) (hb : 1 ≤ β) :
    Jet (fun Y => Real.exp (-β * wilson Y)) X (6 * Real.exp (-β * wilson X))
      (1 + β*(bulk N * M)) :=
  (h.energy_sum hx).damped (zero_le_one.trans hb)

end ChargeLimit.BoxLaw
