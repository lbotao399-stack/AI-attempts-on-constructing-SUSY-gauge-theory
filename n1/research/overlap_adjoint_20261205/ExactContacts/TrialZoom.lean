import ExactContacts.TrialRow
import ExactContacts.GaugeTube

/-!
# Comparing a target at the scale of the link trials
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

variable {B : ℝ}

def home (i : Fin 4) : ℝ := if i = 0 then 1 else 0

def zoom (R B : ℝ) (i : Fin 4) (x : ℝ) := home i + (B/R)*(x - home i)

theorem zoom_trial (b : 1 ≤ B) (p : 1 ≤ R) (j : Fin 4) (l : Fin J) :
    zoom R B j (trial B j l) = trial R j l := by
  have h : 0 < J := Fin.pos l
  unfold zoom home trial
  rw [add_sub_cancel_left]
  congr 1
  field_simp
  ring

theorem zoom_degree (R B : ℝ) (i : Fin 4) : Degree 1 fun t => (zoom R B i t : ℂ) := by
  simp only [zoom,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub,sub_eq_add_neg]
  exact (Degree.const _ _).add ((Degree.variable_real.add (Degree.const _ _)).scale _)

def Fits (R B : ℝ) (q : Fin 4 → ℝ) : Prop :=
  ∀ j, ∃ x : ℝ, |x| ≤ 1 ∧ zoom R B j x = q j

def Reaches (R B : ℝ) (u v : SU2) : Prop :=
  ∃ q, radiusSq q = 1 ∧ (∀ j, |q j| ≤ 1) ∧ Fits R B q ∧ step q = u*v⁻¹

theorem reaches_all (p : 1 ≤ R) (u v : SU2) : Reaches R R u v := by
  obtain ⟨q,h,w,e⟩ := step_surjective (u*v⁻¹)
  refine ⟨q,h,w,fun j => ⟨q j,w j,?_⟩,e⟩
  rw [zoom,div_self (by positivity : R ≠ 0),one_mul,add_sub_cancel]

theorem fits_near (b : 1 ≤ B) (p : 1 ≤ R) {q : Fin 4 → ℝ}
    (a : q 0 ≤ 1) (h : ∀ j, |q j - home j| ≤ B/R) : Fits R B q := by
  intro j
  have k := abs_le.mp (h j)
  have u : 0 < B/R := by positivity
  refine ⟨home j + (q j-home j)/(B/R),abs_le.mpr ?_,?_⟩
  · have l := (le_div_iff₀ u).mpr
      (show (-1:ℝ)*(B/R) ≤ q j - home j by linarith only [k.1])
    by_cases e : j = 0
    · subst j
      rw [show home 0 = 1 from rfl] at l ⊢
      have t := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr a) u.le
      constructor <;> linarith
    have v := (div_le_one u).mpr k.2
    rw [show home j = 0 from if_neg e] at v l ⊢
    constructor <;> linarith
  rw [zoom,add_sub_cancel_left,mul_div_cancel₀ _ u.ne',add_sub_cancel]

end ExactContacts.Fluctuation
