import ExactContacts.InverseLink

/-!
# Simultaneous trials on every link in a patch
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

variable {B r η : ℝ} {m : ℕ} {F : Config n → ℂ}
omit [NeZero n]

theorem inverse_block (e : OnCurves d F) (p : 1 ≤ R) (b : 1 ≤ B)
    (y : 0 ≤ r) (t : 0 < η) (u₀ : J = 4^m) (q₀ : max 1 (r/η) ≤ 2^m)
    (A U : Config n) (s : Finset (Link n)) (reach : ∀ l ∈ s, Reaches R B (A l) (U l)) :
    avg (fun z : Choices n J => inverseTest d r η (F (randomize R A U s z))) ≤
      (rowPrice d B ^ 4)^s.card * inverseTest d r η (F A) := by
  haveI : NeZero J := ⟨by rw [u₀]; positivity⟩
  induction s using Finset.induction_on with
  | empty =>
    have a (z : Choices n J) : randomize R A U ∅ z = A := by ext1 l; simp [randomize]
    simp only [a,Finset.card_empty,pow_zero,one_mul,avg_const,le_refl]
  | @insert l s a ih =>
    have v (z : Choices n J) := inverse_link e p b y t u₀ q₀
      (randomize R A U s z) l (U l) (A l) (reach l (Finset.mem_insert_self _ _))
    have w (z : Choices n J) : Function.update (randomize R A U s z) l (A l) =
        randomize R A U s z := by
      have f : randomize R A U s z l = A l := if_neg a
      exact f ▸ Function.update_eq_self l (randomize R A U s z)
    rw [Finset.card_insert_of_not_mem a,pow_succ',mul_assoc,←avg_replace _ l]
    simp only [randomize_add]
    simp only [w] at v
    refine (avg_mono v).trans ?_
    rw [avg_constant]
    exact mul_le_mul_of_nonneg_left (ih fun j c => reach j (Finset.mem_insert_of_mem c)) (by positivity)

end ExactContacts.Fluctuation
