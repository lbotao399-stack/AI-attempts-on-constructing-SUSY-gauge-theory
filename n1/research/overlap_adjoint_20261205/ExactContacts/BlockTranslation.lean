import ExactContacts.DisjointCopies
import ExactContacts.TrialBlock

/-!
# Independent link rotations on a packing, exactly preserving product Haar
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

variable {s : Finset (Link n)} {T : Finset (Site n)}

def Supported (s : Finset (Link n)) (F : Config n → ℂ) : Prop :=
  ∀ U V, (∀ l ∈ s, U l = V l) → F U = F V

open scoped Classical in
def multiplier (s : Finset (Link n)) (R : ℝ) (z : T → Choices n J) : Config n :=
  fun l => if h : ∃ x : T, l ∈ displaced s x then
    step (draw R (z h.choose ((shift h.choose.val).links.symm l))) else 1

theorem multiplier_on (w : Apart s T) (R : ℝ) (z : T → Choices n J)
    (x : T) {l : Link n} (b : l ∈ s) :
    multiplier s R z ((shift x.val).links l) = step (draw R (z x l)) := by
  have a : (shift x.val).links l ∈ displaced s x := Finset.mem_image_of_mem _ b
  have r : ∃ y : T, (shift x.val).links l ∈ displaced s y := ⟨x,a⟩
  rw [multiplier,dif_pos r,apart_unique w r.choose_spec a,Equiv.symm_apply_apply]

theorem multiplier_bound (s : Finset (Link n)) (p : 1 ≤ R)
    (z : T → Choices n J) (l : Link n) :
    ‖(1:Mat2) - fundamental (multiplier s R z l)‖ ≤ 4/R := by
  unfold multiplier
  split
  · exact draw_distance p _
  rw [show fundamental 1 = 1 from rfl,sub_self,norm_zero]
  positivity

theorem sample_read {F : Config n → ℂ} (b : Supported s F) (w : Apart s T) (R : ℝ)
    (z : T → Choices n J) (A U : Config n) (x : T) :
    F ((shift x.val).cfg (multiplier s R z * U)) =
      F (randomize R A ((shift x.val).cfg U) s (z x)) := by
  apply b
  intro l u
  change multiplier s R z ((shift x.val).links l) * U ((shift x.val).links l) = _
  rw [multiplier_on w R z x u,randomize_on A _ s _ l u]
  rfl

omit [NeZero n] in
theorem multiply_haar (W : Config n) (f : Config n → ℝ) :
    (∫ U, f (W*U) ∂linkMeasure n) = ∫ U, f U ∂linkMeasure n := by
  let e : Config n ≃ᵐ Config n :=
    MeasurableEquiv.piCongrRight fun l : Link n => MeasurableEquiv.mulLeft (W l)
  have h : MeasurePreserving e (linkMeasure n) (linkMeasure n) :=
    measurePreserving_pi (α:=fun _ : Link n => SU2) (β:=fun _ => SU2)
      (fun _ => gaugeHaar) (fun _ => gaugeHaar) (f:=fun l x => W l * x)
      fun _ => measurePreserving_mul_left _ _
  exact h.integral_comp' (g:=f)

end ExactContacts.Fluctuation
