import LocalBounds.IntegerTable
import LocalBounds.WilsonWidth
/-! Local control of a shell sum in the norm of bounded operators.
Only countably many physical bands are used. In particular, H is
not assumed separable. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
open Compose Continuum
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}

local notation "OpH" => H →L[ℂ] H

variable {n : ℕ} {M : ℝ} {X : ℕ → H →L[ℂ] H}

variable {Y : ℝ → ℕ → H →L[ℂ] H}

def Compose.boundedWindows (Y : ℝ → ℕ → OpH) (n : ℕ) : Prop :=
  ∀ b : ℝ, 0 ≤ b → ∃ M : ℝ, ∀ t : ℝ, |t| ≤ b → integerBound (Y t) M n

omit [CompleteSpace H] in
theorem Compose.bounded_at (h : boundedWindows Y n) (t : ℝ) :
    ∃ M : ℝ, integerBound (Y t) M n := by
  obtain ⟨C,hC⟩ := h |t| (abs_nonneg _)
  exact ⟨C,hC t le_rfl⟩

omit [CompleteSpace H] in
theorem Compose.bounded_raise (h : boundedWindows Y n) {d : ℕ} (e : n ≤ d) :
    boundedWindows Y d := by
  intro b hb
  obtain ⟨C,hC⟩ := h b hb
  exact ⟨C,fun t ht => integer_raise (hC t ht) e⟩

theorem Compose.integer_measurable (s : Sector D) (h : boundedWindows Y n)
    (a : ∀ k, StronglyMeasurable (fun t => Y t k)) :
    StronglyMeasurable (fun t => integerTable s n (Y t)) := by
  let f (p : ℕ × ℕ) (t : ℝ) := shellMatrix s n p (Y t)
  have hm (p : ℕ × ℕ) : StronglyMeasurable (f p) := by
    let L : OpH → OpH := fun B => tableWeight (n+3) p • (s.panel p.1 * B * s.panel p.2)
    have hc : Continuous L := by unfold L; fun_prop
    have z : f p = L ∘ fun t => Y t (p.1+p.2) :=
      funext fun t => shell_matrix_apply s n p (Y t)
    rw [z]
    exact hc.comp_stronglyMeasurable (a _)
  let F (S : Finset (ℕ × ℕ)) (t : ℝ) := ∑ p ∈ S, f p t
  refine stronglyMeasurable_of_tendsto (f:=F) atTop ?_ (tendsto_pi_nhds.mpr ?_)
  · intro S
    induction S using Finset.induction_on with
    | empty => simpa only [F,Finset.sum_empty] using (stronglyMeasurable_const :
        StronglyMeasurable (fun _ : ℝ => (0:OpH)))
    | @insert p S hp ih =>
      have e : F (insert p S) = fun t => f p t + F S t :=
        funext fun _ => Finset.sum_insert hp
      rw [e]
      exact (hm p).add ih
  intro t
  obtain ⟨C,b⟩ := bounded_at h t
  rw [integer_table_sum s b]
  exact (shell_matrix_sum s b).hasSum

theorem Compose.integer_local (s : Sector D) (h : boundedWindows Y n)
    (a : ∀ k, StronglyMeasurable (fun t => Y t k)) (b : ℝ) (hb : 0 ≤ b) :
    IntervalIntegrable (fun t => integerTable s n (Y t)) volume 0 b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
  obtain ⟨C,hC⟩ := h b hb
  have hi : IntegrableOn (fun _ : ℝ => C * ∑' p, tableBound p) (Ioc (0:ℝ) b) volume :=
    integrableOn_const.mpr (Or.inr measure_Ioc_lt_top)
  apply hi.mono' (integer_measurable s h a).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact integer_table_norm s (hC t (by rw [abs_of_pos ht.1]; exact ht.2))

#print axioms XuGap.Compose.bounded_at
#print axioms XuGap.Compose.bounded_raise
#print axioms XuGap.Compose.integer_measurable
#print axioms XuGap.Compose.integer_local
end XuGap
