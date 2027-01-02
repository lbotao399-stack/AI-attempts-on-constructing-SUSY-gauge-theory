import ExactContacts.MassError

/-!
# A mass interval depending only on the number of lattice sites
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

def smallMass (n : ℕ) := strength n ^ 2 / Fintype.card (Slot n)

theorem slots_pos (n : ℕ) [NeZero n] : (1:ℝ) ≤ Fintype.card (Slot n) := by
  rw [Fintype.card_congr (slotOrder n),Fintype.card_fin,slotCount_eq]
  exact_mod_cast Nat.mul_pos (by norm_num : 0 < 12) (pow_pos (NeZero.pos n) 4)

theorem mass_interval (n : ℕ) [NeZero n] : 0 < smallMass n ∧ smallMass n ≤ 1 := by
  have p := strength_pos n
  have c := zero_lt_one.trans_le (slots_pos n)
  exact ⟨div_pos (pow_pos p _) c,(div_le_one c).mpr
    ((pow_le_one₀ p.le (strength_le n)).trans (slots_pos n))⟩

theorem interval_error {d K q : ℝ} (k : 1 ≤ K) (a : 0 < d) (b : 0 < q) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ m : ℝ, m ≤ smallMass n → ∀ β : ℝ,
      K^(n^4) * (Real.exp β^(6*n^4) * Real.sqrt (Fintype.card (Slot n) * m)) ≤
        q^(n^4) * (Real.exp β^(6*n^4) * (d*(n:ℝ)⁻¹^9)^(n^4)) := by
  have p := zero_lt_one.trans_le k
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.eventually_le_const
    (show 0 < q*d/K by positivity)] with n t
  intro _ m h β
  have v := zero_lt_one.trans_le (slots_pos n)
  have u := Real.sqrt_le_sqrt ((le_div_iff₀' v).mp h)
  rw [Real.sqrt_sq (strength_pos n).le] at u
  rw [mul_left_comm,mul_left_comm (q^_)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (mul_le_mul_of_nonneg_left u (by positivity)).trans ?_
  rw [strength,←mul_pow,←mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [show K*(n:ℝ)⁻¹^10 = (n:ℝ)⁻¹*K*(n:ℝ)⁻¹^9 by ring,←mul_assoc q d]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ p).mp t) (by positivity)

variable {P : Programme} (X : Xi.Auxiliary P)

theorem vacuum_relative {q : ℝ} (h : 0 < q) :
    ∀ᶠ N in atTop, ∀ i : ℕ, P.tr.β i N ≤ (X.size N:ℝ)^2 →
    ∀ m : ℝ, 0 ≤ m → m ≤ smallMass (X.size N) →
      |(Magnetic.vacuum (X.size N) (P.tr.β i N) m).re -
        (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re| ≤
      q^((X.size N)^4) * (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re := by
  obtain ⟨c,u,L,t⟩ := vacuum_base
  filter_upwards [(size_tends X).eventually (interval_error le_rfl u h),
    (size_tends X).eventually (eventually_ge_atTop L)] with N a l
  intro i v m e p
  have z := a m p (P.tr.β i N)
  rw [one_pow,one_mul] at z
  exact (vacuum_error (X.lattice N) (P.tr.β_nonneg i N) e (p.trans (mass_interval _).2)).trans
    (z.trans (mul_le_mul_of_nonneg_left (t (X.lattice N) l _ (P.tr.β_nonneg i N) v)
      (by positivity)))

end ExactContacts.Marked
