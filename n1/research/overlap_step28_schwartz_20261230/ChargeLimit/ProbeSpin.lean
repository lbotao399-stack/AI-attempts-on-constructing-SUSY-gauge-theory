import ChargeLimit.ProbeCompare
import ChargeLimit.ProbeTile
import ChargeLimit.VertexSign

/-! The four conjugations act by exact sign changes on the ordered three-axis chart. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Laplace.Probe

open scoped ContDiff

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord Face faces)
open Chart (Box field slot link)
open Tree (Mat Vec)
open FreeHessian (shifted readL)
variable {N : ℕ+} {β r R s C K D κ : ℝ} {c : SU2 → ℝ} {X W : Chart.Field N}
  {V : GaugeField N} {Y : Links (Free N)} {p : Face N}


open Thermal.Model (quarter inward rotate)
open Matrix

def flip (i : Spins) (b : Fin 3) (x : ℝ) : ℝ :=
  if i = none ∨ i = some b then x else -x

def group (i : Spins) := Option.elim i (1:SU2) quarter

def signs (i : Spins) : Chart.Field N →ₗ[ℝ] Chart.Field N where
  toFun X j := flip i j.2 (X j)
  map_add' X Y := by
    funext j
    simp only [flip,Pi.add_apply]
    split <;> ring
  map_smul' t X := by
    funext j
    simp only [flip,Pi.smul_apply,RingHom.id_apply]
    split <;> simp

def turns (N : ℕ+) : Turns (Chart.Field N) where
  act := signs
  cancel X := by
    funext j
    rw [Finset.sum_apply]
    change ∑ i : Option (Fin 3), flip i j.2 (X j) = 0
    rw [Fintype.sum_option,Fin.sum_univ_three]
    generalize j.2 = b
    fin_cases b <;> simp +decide [flip]
  small i X := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg X)).mpr fun j => ?_
    change ‖flip i j.2 (X j)‖ ≤ _
    unfold flip
    split <;> simpa using norm_le_pi_norm X j

lemma turn_axis (i : Spins) (a : Fin 3) (x : ℝ) :
    Tree.axis a (flip i a x) 1 = (group i)⁻¹ * Tree.axis a x 1 * group i := by
  cases i with
  | none => simp [flip,group]
  | some b =>
    apply Subtype.ext
    change _ = inward (quarter b) (Tree.axis a x 1).val
    rw [Thermal.Model.turn]
    by_cases h : b = a
    · subst b
      simp only [flip,or_true,if_true,Tree.axis,Adapter.old,arc,Matrix.mul_add,Matrix.mul_smul,
        Matrix.mul_one,pauli_sq,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul]
    simp only [flip,Option.some.injEq,reduceCtorEq,false_or,if_neg h,Tree.axis,Adapter.old,mul_one,
      mul_neg,arc,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg]
    simp only [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,Matrix.add_mul,Matrix.smul_mul,
      pauli_sq,FreeHessian.anti h,neg_smul,smul_neg]

lemma turn_field (i : Spins) (X : Chart.Field N) :
    field ((turns N).act i X) = rotate (group i)⁻¹ (field X) := by
  funext e
  change Tree.chart (fun a => flip i a (X (e,a))) 1 =
    (group i)⁻¹ * Tree.chart (fun a => X (e,a)) 1 * ((group i)⁻¹)⁻¹
  simp only [Tree.chart,turn_axis,inv_inv]
  group

end ChargeLimit.Laplace.Probe
