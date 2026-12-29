import XuGap.WardFrameLinear
import XuGap.WardGaussian
import XuGap.WardDomain
import XuGap.WardLinkFlowOps

/-!
# A local domain for the full measured test algebra
-/

noncomputable section
open scoped Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
namespace XuGap.Measured

variable {Ω : Type} [TopologicalSpace Ω] {T : LinkFlow Ω} {x : Ω}
    {J : Type} [Fintype J]

def regularRow (T : LinkFlow Ω) (x : Ω) (u : Ω → Test J) : Prop :=
  ∀ i, Along T (fun y => u y i) x

theorem regular_charge {u v : Ω → Test J} (C : Matrix J J ℂ)
    (hu : regularRow T x u) (hv : regularRow T x v) :
    Along T (fun y => chargePair C (u y) (v y)) x := by
  have h (i : J) : Along T (fun y => (v y ᵥ* C) i) x :=
    along_sum Finset.univ (fun j y => v y j * C j i)
      (fun j => (hv j).times (along_const _))
  exact along_sum Finset.univ (fun i y => (v y ᵥ* C) i * u y i)
    (fun i => (h i).times (hu i))

def localDomain (n : ℕ) (T : LinkFlow Ω) (x : Ω) :
    Domain (physicalFrame n) Ω where
  unit := 1
  empty := fun _ => leftErase_empty _
  row := regularRow T x
  coeff := fun c => Along T c x
  row_add := fun h k i => (h i).plus (k i)
  row_sub := fun h k i => (h i).sub (k i)
  const := fun _ => along_const _
  add := fun h k => h.plus k
  pair := fun hu hv => regular_charge charge hu hv

theorem along_row_eval [DecidableEq J] {u : Ω → Test J} (h : regularRow T x u)
    (W : Ω → Test J →ₗ[ℂ] ℂ) (hw : ∀ a, Along T (fun y => W y a) x) :
    Along T (fun y => W y (u y)) x := by
  have e (y : Ω) : W y (u y) = ∑ i, u y i * W y (axis i) := by
    have a := congrArg (W y) (axis_expand (u y))
    simpa only [map_sum,map_smul,smul_eq_mul] using a.symm
  simp only [e]
  exact along_sum _ (fun i y => u y i * W y (axis i))
    (fun i => (h i).times (hw (axis i)))

variable {n : ℕ} {A : Ω → Bra (Slot n)}

theorem Span.regular (h : Span (localDomain n T x) A)
    (W : Ω → Ket (Slot n)) (hw : ∀ a, Along T (fun y => W y a) x) :
    Along T (fun y => W y (A y)) x := by
  induction h generalizing W with
  | unit => exact hw _
  | zero => simp only [map_zero]; exact along_const _
  | @prepend u a hu _ ih =>
    apply ih (fun y => (W y).comp ((physicalFrame n).C (u y)))
    intro b
    exact along_row_eval (u := u) hu (fun y => (W y).comp (front_test b))
      (fun c => hw (front_test b c))
  | add _ _ ih jh => simp only [map_add]; exact (ih W hw).plus (jh W hw)
  | sub _ _ ih jh => simp only [map_sub]; exact (ih W hw).sub (jh W hw)
  | @smul c a hc _ ih =>
    have h : Along T c x := hc
    simp only [map_smul,smul_eq_mul]
    exact h.times (ih W hw)

#print axioms XuGap.Measured.regularRow
#print axioms XuGap.Measured.regular_charge
#print axioms XuGap.Measured.localDomain
#print axioms XuGap.Measured.along_row_eval
#print axioms XuGap.Measured.Span.regular

end XuGap.Measured
