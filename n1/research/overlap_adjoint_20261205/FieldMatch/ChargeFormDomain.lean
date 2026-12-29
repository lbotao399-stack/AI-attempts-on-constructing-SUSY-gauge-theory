import ChargeVacuum

/-!
# The common chiral domain is exactly the finite energy form domain
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5400
open Continuum (Sector Motion Generators Charges Grading Ops)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {g : Generators m}
    {e : Grading s} {q : Charges g e}

def finiteEnergyForm (s : Sector D) (x : H) : Prop :=
  ∃ K : ℝ, ∀ n : ℕ,
    (⟪s.cut.core (Nat.cast_nonneg n) x,
      s.energy (s.cut.core (Nat.cast_nonneg n) x)⟫_ℂ).re ≤ K

theorem chiral_form_domain (q : Charges g e) (x : H) :
    (∀ i, x ∈ (q.Q i).unbounded.closure.domain ∧
      x ∈ (q.Q i).unbounded.closure.adjoint.domain) ↔ finiteEnergyForm s x := by
  simp_rw [fun i => (chiral_closures q i).1,fun i => cut_squares (Q_energy q i),
    fun i => cut_squares (bar_energy q i)]
  constructor
  · intro h
    choose K hK using fun i => (h i).1
    choose L hL using fun i => (h i).2
    refine ⟨(∑ i, (K i + L i))/4,fun n => ?_⟩
    have eq := q.physical.charge_cost (s.cut.core (Nat.cast_nonneg n) x)
    rw [q.time] at eq
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<4),mul_comm,← eq]
    exact Finset.sum_le_sum fun i _ => add_le_add (hK i n) (hL i n)
  rintro ⟨K,k⟩ i
  have h (n : ℕ) :
      ‖(q.Q i).act (s.cut.core (Nat.cast_nonneg n) x)‖^2 +
      ‖(q.Q i).dagger.act (s.cut.core (Nat.cast_nonneg n) x)‖^2 ≤ 4*K := by
    have b := q.physical.component (s.cut.core (Nat.cast_nonneg n) x) i
    rw [q.time] at b
    exact b.trans (mul_le_mul_of_nonneg_left (k n) (by norm_num))
  exact ⟨⟨4*K,fun n => (le_add_of_nonneg_right (sq_nonneg _)).trans (h n)⟩,
    ⟨4*K,fun n => (le_add_of_nonneg_left (sq_nonneg _)).trans (h n)⟩⟩

theorem real_form_domain (q : Charges g e) (x : H) (hx : finiteEnergyForm s x) (z w : ℂ) :
    x ∈ (q.realOp z w).unbounded.closure.domain := by
  have k := (chiral_form_domain q x).mpr hx
  have a (i) := (cut_cauchy (Q_energy q i) x).mp (k i).1
  have b (i) := (cut_cauchy (bar_energy q i) x).mp
    (by rw [← (chiral_closures q i).1]; exact (k i).2)
  obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete (a 0)
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete (a 1)
  obtain ⟨r,hr⟩ := cauchySeq_tendsto_of_complete (b 0)
  obtain ⟨t,ht⟩ := cauchySeq_tendsto_of_complete (b 1)
  exact (cut_cauchy (real_energy q z w) x).mpr
    (((hu.const_smul z).add (hv.const_smul w)).add
      ((hr.const_smul (conj z)).add (ht.const_smul (conj w)))).cauchySeq

#print axioms XuGap.EnergyUnits.chiral_form_domain
#print axioms XuGap.EnergyUnits.real_form_domain

end EnergyUnits
end XuGap
