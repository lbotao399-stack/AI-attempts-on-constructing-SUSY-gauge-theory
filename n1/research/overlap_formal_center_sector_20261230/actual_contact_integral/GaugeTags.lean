import Collar
import Pauli
import GaugePolar

/-! Four oriented leaves with one face sign per lower corner. The sampled
spinor profile is fixed, while both available color tags depend on the links. -/
set_option autoImplicit false
set_option maxRecDepth 6500
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.SU.Pair YM.CF.Lat YM.CF.Fock
open Actual1655 Actual1655.Physical Actual1655.Transport MeasureTheory
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Gauge1655
variable {N : Side} {n : ℕ}
abbrev Faces (N : Side) := Site N → Axis → Axis → Bool

def plane : Fin 6 → Axis × Axis := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

def leaf (x : Site N) (i j : Axis) : Fin 4 → Site N × Walk :=
  ![(x, square i j),
    (x - step i, [posDir j, negDir i, negDir j, posDir i]),
    (x - step i - step j, [negDir i, negDir j, posDir i, posDir j]),
    (x - step j, [negDir j, posDir i, posDir j, negDir i])]

def loopAt (b : Faces N) (x : Site N) (i j : Axis) (l : Fin 4) (U : Bkg N) : E :=
  let q := leaf x i j l
  (if b q.1 i j then central else 1) * travel U x q.2

def curl (b : Faces N) (x : Site N) (i j : Axis) (U : Bkg N) : Op F :=
  ((1:ℂ)/8) • ∑ l : Fin 4,
    (fund (loopAt b x i j l U) - star (fund (loopAt b x i j l U)))

def clover (β : ℝ) (b : Faces N) (x : Site N) (U : Bkg N) : Array36 :=
  Matrix.of fun c p =>
    Transport.coeff c (curl b x (plane p).1 (plane p).2 U) / ((2 / Real.sqrt β : ℝ) : ℂ)

theorem curlContinuous (b : Faces N) (x : Site N) (i j : Axis) :
    Continuous (curl b x i j) := by
  unfold curl
  refine (continuous_const (y := (1:ℂ)/8)).smul ?_
  refine continuous_finsetSum _ fun l _ => ?_
  have h : Continuous (loopAt b x i j l) :=
    continuous_const.mul (travel_continuous x (leaf x i j l).2)
  exact (fund_cont.comp h).sub (fund_cont.comp h).star

theorem cloverContinuous (β : ℝ) (b : Faces N) (x : Site N) :
    Continuous (clover β b x) := by
  apply continuous_matrix
  intro c p
  have h := curlContinuous b x (plane p).1 (plane p).2
  simp only [clover,Matrix.of_apply,Transport.coeff,Matrix.trace_fin_two]
  have t := (continuous_const (y := generator c)).mul h
  exact (continuous_const.mul ((t.matrix_elem 0 0).add (t.matrix_elem 1 1))).div_const _

theorem curlStar (b : Faces N) (x : Site N) (i j : Axis) (U : Bkg N) :
    star (curl b x i j U) = -(curl b x i j U) := by
  simp only [curl,star_smul,star_sum,star_sub,star_star]
  simp only [← neg_sub (fund _) (star (fund _)),Finset.sum_neg_distrib,smul_neg]
  simp

theorem cloverReal (β : ℝ) (b : Faces N) (x : Site N) (U : Bkg N) :
    (clover β b x U)ᴴ = (clover β b x U)ᵀ := by
  ext p c
  let T := curl b x (plane p).1 (plane p).2 U
  have t : star (generator c * T).trace = (generator c * T).trace := by
    rw [← Matrix.trace_conjTranspose,← Matrix.star_eq_conjTranspose,star_mul,
      generator_star,show star T = -T from curlStar ..,neg_mul_neg,Matrix.trace_mul_comm]
  change star ((-2:ℂ) * (generator c * T).trace / ((2 / Real.sqrt β : ℝ) : ℂ)) = _
  rw [star_div₀,star_mul',t,star_neg,star_ofNat]
  simp only [Complex.star_def,Complex.conj_ofReal]
  rfl

structure Tag (N : Side) where
  usePolar : Bool
  face : Fin 6
  spin : Site N → SpinIdx → ℂ

def tagged (a β : ℝ) (b : Faces N) (e : Site N ≃ Fin n) (U : Bkg N)
    (r : Tag N) (i : Slots n) : ℂ :=
  let x := e.symm (siteOf i)
  let Y := clover β b x U
  (a : ℂ)^2 * r.spin x (spinOf i) *
    (if r.usePolar then polar Y else Y) (colorOf i) r.face

instance linkFinite (N : Side) : IsFiniteMeasure (linkHaar N) := by
  unfold linkHaar
  infer_instance

theorem taggedGood (a β : ℝ) (b : Faces N) (e : Site N ≃ Fin n) (r : Tag N)
    (i : Slots n) : (bochner (linkHaar N)).good (fun U => tagged a β b e U r i) := by
  let x := e.symm (siteOf i)
  refine (bochner (linkHaar N)).mul
    ((bochner (linkHaar N)).const ((a : ℂ)^2 * r.spin x (spinOf i))) ?_
  by_cases hp : r.usePolar = true
  · simp only [hp,if_true]
    exact polarGood _ (cloverContinuous β b x) _ _
  · simp only [hp]
    exact good_continuous _ ((cloverContinuous β b x).matrix_elem _ _)

end Gauge1655
