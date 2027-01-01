import ExactContacts.TimeLinks

/-!
# Exact product law for a temporal strip with open time endpoints
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GaugeMass
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open MeasureTheory XuGap.MagneticGrid Marked
variable {R β : ℝ} {u : SU2}
open LatticeMove (plaq)
open XuGap.ActualU1WilsonFrameU01 (advancePerm)
attribute [local instance] linkProb
variable {n : ℕ} [NeZero n] {l j : Link n} {s : Finset (Link n)}

def timeProduct (s : Finset (Link n)) (R : ℝ) (A : Config n) :=
  ∏ j ∈ s, gaussian R (timeFace j A)

theorem timeProduct_continuous (s : Finset (Link n)) (R : ℝ) :
    Continuous (timeProduct s R) :=
  continuous_finset_prod _ fun j _ => (gaussian_continuous R).comp (timeFace_continuous j)

theorem timeProduct_positive (s : Finset (Link n)) (R : ℝ) (A : Config n) :
    0 < timeProduct s R A := Finset.prod_pos (fun _ _ => gaussian_pos _ _)

theorem remove_time (R : ℝ) (h : l ∈ strips n) (t : l ∈ s)
    (q : ∀ j ∈ s, j.1.1.val ≤ l.1.1.val) :
    (∫ A, timeProduct s R A ∂linkMeasure n) =
      faceAverage R * ∫ A, timeProduct (s.erase l) R A ∂linkMeasure n := by
  have w (A : Config n) : timeProduct s R A = gaussian R (timeFace l A) *
      timeProduct (s.erase l) R A := (s.mul_prod_erase _ t).symm
  simp_rw [w]
  refine freely_multiply (far l) _ _ _ (fun A => A (l.1,0))
    (fun A => A (far l) * (A (advance l.1 l.2,0))⁻¹ * (A l)⁻¹)
    (timeProduct_continuous _ _) (continuous_apply _) (by fun_prop) ?_ (timeFace_free h)
  intro u A
  refine Finset.prod_congr rfl fun j b => congrArg (gaussian R) ?_
  have z := Finset.mem_erase.mp b
  exact timeFace_fixed h (q _ z.2) z.1 u A

theorem time_average (R : ℝ) (h : s ⊆ strips n) :
    (∫ A, timeProduct s R A ∂linkMeasure n) = faceAverage R ^ s.card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with a|b
    · simp [a,timeProduct]
    obtain ⟨l,t,v⟩ := s.exists_max_image (fun l => l.1.1.val) b
    rw [remove_time R (h t) t v,ih _ (s.erase_ssubset t) ((s.erase_subset _).trans h),
      ←pow_succ',Finset.card_erase_add_one t]

end ExactContacts.Radial
