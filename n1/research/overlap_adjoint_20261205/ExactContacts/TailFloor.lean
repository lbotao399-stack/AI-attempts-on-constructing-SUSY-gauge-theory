import ExactContacts.ChiralTests
import ExactContacts.SourceScale

/-!
# The total weight beyond one fixed separation pays a uniform volume floor
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

variable {P : Programme} (X : Xi.Auxiliary P)

theorem tail_floor :
    ∃ r : ℝ, 0 < r ∧ ∃ d : ℝ, 0 < d ∧ ∀ᶠ N in atTop, ∀ i : ℕ, 2*X.d ≤ P.tr.side i →
      P.tr.β i N ≤ (X.size N:ℝ)^2 →
      Real.exp (P.tr.β i N)^(6*(X.size N)^4) * (d*(X.size N:ℝ)⁻¹^9)^((X.size N)^4) ≤
        undividedTail (n:=X.size N) (P.tr.β i N) r := by
  have a : X.f ≠ 0 := fun z => X.f_int (by simp [z])
  have b : X.g ≠ 0 := fun z => X.g_int (by simp [z])
  obtain ⟨d,u,y⟩ := pair_base (original_profiles X) a b
  obtain ⟨r,l,C,c,v⟩ := fixed_spread (original_profiles X)
  refine ⟨r/2,half_pos l,min 1 (2/(5*C))*d,by positivity,?_⟩
  filter_upwards [y] with N z
  intro i s h
  have p := (z i s h).trans (v i s N)
  have m := spread_le (X.lattice N) (P.tr.β i N) (half_pos l)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at m
  have q := power_constant (by positivity : 0 < 2/(5*C))
    (pow_pos (NeZero.pos (X.size N)) 4)
  rw [mul_assoc _ d,mul_pow (min _ _),mul_left_comm]
  refine le_trans (mul_le_mul q p (by positivity) (by positivity)) ?_
  have f (x : ℝ) : (2/(5*C))*(C*x) = 2*x/5 := by field_simp; ring
  rw [f,div_le_iff₀' (by norm_num : (0:ℝ)<5)]
  exact m

def singleTail (r : ℝ) (i N : ℕ) :=
  normalizedTail X r i N (strength (X.size N)) / strength (X.size N)^4

theorem strength_tail :
    ∃ R : ℝ, 0 < R ∧ ∀ q : ℝ, 0 < q → ∀ᶠ N in atTop, ∀ i : ℕ, 2*X.d ≤ P.tr.side i →
      P.tr.β i N ≤ (X.size N:ℝ)^2 → ∀ r : ℝ, 0 < r →
      awayMass X i N r ≤ singleTail X r i N ∧
        singleTail X r i N ≤ awayMass X i N r + q^((X.size N)^4) * awayMass X i N R := by
  obtain ⟨R,u,d,y,t⟩ := tail_floor X
  refine ⟨R,u,fun q a => ?_⟩
  filter_upwards [t,(size_tends X).eventually (probe_loss le_rfl y a)] with N w e
  intro i s b r p
  refine (away_bracket X p i N).relative (X.size N) ?_
  have k := e _ (P.tr.β_nonneg i N) (tailMask (X.size N) r)
    (fun _ _ => by unfold tailMask; split <;> norm_num)
  have g := k.trans (mul_le_mul_of_nonneg_left (w i s b) (by positivity))
  rw [normalizedTail,chiralTail,away_formula,←mul_div_assoc,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (MagneticVacuum.original_pos X i N).le
  rw [mul_left_comm (strength _),mul_left_comm (q^_)]
  exact mul_le_mul_of_nonneg_left g (scale_pos X i N).le

end ExactContacts.Marked
