import ExactContacts.PairBase
import ExactContacts.SmallSets
import ExactContacts.SampleCap

/-!
# The measured costs of regions of small Haar volume
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

variable {P : Programme} {X : Xi.Auxiliary P} {f g : GoT.Test}
    {q : ℝ} (p : 0 < q)

include p

theorem vacuum_loss :
    ∃ δ : ℝ, 0 < δ ∧ ∃ L : ℕ, ∀ b : Geometry, L ≤ b.n →
      ∀ β : ℝ, 0 ≤ β → β ≤ (b.n:ℝ)^2 → ∀ S : Set (Config b.n), scarce δ S →
      (∫ A in S, twistedGauge β A * emptyRead A ∂linkMeasure b.n) ≤
        q^(b.n^4) * (Magnetic.vacuum b.n β 0).re := by
  obtain ⟨d,u,L,y⟩ := vacuum_base
  refine ⟨q*d/1,by positivity,L,fun b l β h e S w => ?_⟩
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine le_trans (scarce_integral one_pos w _ fun A _ => ?_)
    (mul_le_mul_of_nonneg_left (y b l β h e) (by positivity))
  rw [one_pow,one_mul,Real.norm_of_nonneg (mul_nonneg (gauge_positive _ _) (empty_bound _).1)]
  exact vacuum_cap h A

theorem pair_loss (t : Profiles X.d f g) (a : f ≠ 0) (b : g ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N in atTop, ∀ i : ℕ, 2*X.d ≤ P.tr.side i →
      P.tr.β i N ≤ (X.size N:ℝ)^2 → ∀ S : Set (Config (X.size N)), scarce δ S →
      (∫ A in S, (density X i N f g A).re ∂linkMeasure (X.size N)) ≤
        q^((X.size N)^4) * total X i N f g := by
  obtain ⟨d,u,y⟩ := pair_base t a b
  let K := 1 + 2 * ‖folded X.d f‖ * ‖folded X.d g‖
  have k : 0 < K := by unfold K; positivity
  refine ⟨q*d/K,by positivity,?_⟩
  filter_upwards [y] with N v
  intro i s h S w
  refine (le_abs_self _).trans ?_
  rw [←Real.norm_eq_abs]
  exact (scarce_integral k w _ (fun A _ => density_cap t i N s A)).trans
    (mul_le_mul_of_nonneg_left (v i s h) (by positivity))

theorem spread_loss (X : Xi.Auxiliary P) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ r : ℝ, 0 < r ∧ ∀ᶠ N in atTop, ∀ i : ℕ, 2*X.d ≤ P.tr.side i →
      P.tr.β i N ≤ (X.size N:ℝ)^2 → ∀ S : Set (Config (X.size N)), scarce δ S →
      ∀ R : ℝ, (∫ A in S, spreadDensity (P.tr.β i N) R A ∂linkMeasure (X.size N)) ≤
        q^((X.size N)^4) * spread (X.size N) (P.tr.β i N) r := by
  have a : X.f ≠ 0 := fun z => X.f_int (by simp [z])
  have b : X.g ≠ 0 := fun z => X.g_int (by simp [z])
  obtain ⟨d,u,y⟩ := pair_base (original_profiles X) a b
  obtain ⟨r,l,C,c,v⟩ := fixed_spread (original_profiles X)
  refine ⟨(q/(1+C))*d/2,by positivity,r,l,?_⟩
  filter_upwards [y] with N z
  intro i s h S w R
  refine (le_abs_self _).trans ?_
  rw [←Real.norm_eq_abs]
  refine (scarce_integral (by norm_num : (0:ℝ) < 2) w _
    (fun A _ => spread_cap (X.lattice N) _ A (P.tr.β_nonneg i N) R)).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left ((z i s h).trans (v i s N)) (by positivity)) ?_
  have m : 0 ≤ spread (X.size N) (P.tr.β i N) r :=
    integral_nonneg (spread_nonneg (X.lattice N) _ _)
  rw [←mul_assoc,div_pow,div_mul_eq_mul_div,mul_div_assoc]
  refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
    ((div_le_one (by positivity)).mpr ?_)) m
  refine le_trans (le_add_of_nonneg_left zero_le_one) ?_
  simpa only [pow_one] using pow_le_pow_right₀ (le_add_of_nonneg_right c.le)
    (Nat.one_le_pow 4 _ (NeZero.pos (X.size N)))

end ExactContacts.Marked
