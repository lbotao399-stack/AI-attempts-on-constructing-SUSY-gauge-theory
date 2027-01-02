import Su2Construction.BoxData
import Su2Construction.TimeSigns

/-! No identification of distinct sites in a cube of diameter below
the period. Signs do not disappear when a lift crosses a seam. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000

open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied

variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}

open Torus
variable {n k : ℕ} [NeZero n]

variable {d b l : ℕ} [NeZero l] {x y : CoverSite}


theorem project_coord (x : CoverSite) (j : Fin 4) :
    coord (projectSite n x) j = cls n (x j) := by
  fin_cases j <;> rfl

theorem inCube.mono (hx : inCube d x) (h : d ≤ b) : inCube b x :=
  fun j => (hx j).trans (Int.ofNat_le.mpr h)

theorem inCube.add (hx : inCube d x) (hy : inCube b y) : inCube (d+b) (x+y) := by
  intro j
  rw [Pi.add_apply,Nat.cast_add]
  exact (abs_add_le _ _).trans (add_le_add (hx j) (hy j))

theorem inCube.neg (hx : inCube d x) : inCube d (-x) := by
  intro j
  simpa only [Pi.neg_apply,abs_neg] using hx j

theorem agreesIn.mono {U : Config n} {V : Config l} (h : agreesIn b U V)
    (hd : d ≤ b) : agreesIn d U V :=
  fun z hz => h z (hz.mono hd)

theorem project_injective (hn : 2*d < n) (hx : inCube d x) (hy : inCube d y)
    (h : projectSite n x = projectSite n y) : x = y := by
  funext j
  have hc := congrArg (fun z => coord z j) h
  dsimp only at hc
  rw [project_coord,project_coord] at hc
  have he : cls n (x j + d) = cls n (y j + d) := by rw [cls_add,cls_add,hc]
  have ha := congrArg (fun i : Fin n => (i.val : ℤ)) he
  dsimp only at ha
  rw [cls_value,cls_value] at ha
  have hx' := abs_le.mp (hx j)
  have hy' := abs_le.mp (hy j)
  rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at ha
  omega

theorem project_translate (x y : CoverSite) :
    (translate (n:=n) y).site (projectSite n x) = projectSite n (x+y) := by
  apply site_ext
  intro j
  change coord (shiftSite y (projectSite n x)) j = _
  rw [coord_shift,project_coord,project_coord,Pi.add_apply,cls_add]

theorem sign_sq (n : ℕ) [NeZero n] (x : CoverSite) : liftSign n x * liftSign n x = 1 := by
  rw [liftSign,← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun _ _ => turnSign_sq _ _

theorem sign_star (n : ℕ) [NeZero n] (x : CoverSite) : star (liftSign n x) = liftSign n x := by
  simp only [liftSign,star_prod,turnSign_star]

theorem sign_translate (n : ℕ) [NeZero n] (x y : CoverSite) :
    liftSign n (x+y) = liftSign n x * (translate y).sgn (projectSite n x) := by
  simp only [liftSign,translate_sgn,Pi.add_apply,turn_add,zero_add,project_coord,
    Finset.prod_mul_distrib]

theorem sign_abs (n : ℕ) [NeZero n] (x : CoverSite) : ‖liftSign n x‖ = 1 := by
  have h := congrArg norm (sign_sq n x)
  rw [norm_mul,norm_one] at h
  nlinarith [norm_nonneg (liftSign n x)]

end XuGap.Su2Construction
end
