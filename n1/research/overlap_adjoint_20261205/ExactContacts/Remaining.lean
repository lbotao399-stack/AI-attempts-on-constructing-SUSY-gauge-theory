import ExactContacts.Entropy

/-!
# Removing the same set in both original integrals
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

variable {P : Programme} (X : Xi.Auxiliary P)
  (S : ∀ _i N : ℕ, Set (Config (X.size N)))

def retained (r : ℝ) (i N : ℕ) :=
  ∫ U in (S i N)ᶜ, spreadDensity (P.tr.β i N) r U ∂linkMeasure (X.size N)

def remaining (i N : ℕ) :=
  ∫ U in (S i N)ᶜ, twistedGauge (P.tr.β i N) U * emptyRead U ∂linkMeasure (X.size N)

def Comparison (r : ℝ) (i N : ℕ) : Prop :=
  let v := (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re
  remaining X S i N ≤ v ∧ v ≤ 2 * remaining X S i N ∧
    ∀ R : ℝ, retained X S R i N ≤ spread (X.size N) (P.tr.β i N) R ∧
      spread (X.size N) (P.tr.β i N) R ≤ 2 * retained X S (min r R) i N

omit [NeZero n] in
theorem scarce_mono {S : Set (Config n)} {d e : ℝ} (p : 0 < d)
    (t : d ≤ e) (a : scarce d S) : scarce e S :=
  a.trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right t (by positivity)) _)

theorem comparison :
    ∃ δ : ℝ, 0 < δ ∧ ∃ r : ℝ, 0 < r ∧
      ∀ S : ∀ _i N : ℕ, Set (Config (X.size N)),
      (∀ᶠ i in atTop, ∀ᶠ N in atTop, MeasurableSet (S i N) ∧ scarce δ (S i N)) →
      ∀ᶠ i in atTop, ∀ᶠ N in atTop, Comparison X S r i N := by
  obtain ⟨d,p,r,y,a⟩ := spread_loss (by norm_num : (0:ℝ) < 1/2) X
  obtain ⟨e,u,L,b⟩ := vacuum_loss (by norm_num : (0:ℝ) < 1/2)
  have v := lt_min p u
  refine ⟨min d e,v,r,y,fun T t => ?_⟩
  filter_upwards [P.tr.side_lim.eventually_ge_atTop (2*X.d),t] with i s f
  filter_upwards [running_ceiling X i,a,(size_tends X).eventually_ge_atTop L,f]
    with N h z l w
  have q := P.tr.β_nonneg i N
  have m := MagneticVacuum.original_pos X i N
  have k := pow_le_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    (pow_pos (NeZero.pos (X.size N)) 4).ne'
  have g := (b (X.lattice N) l _ q h _ (scarce_mono v (min_le_right _ _) w.2)).trans
    (mul_le_mul_of_nonneg_right k m.le)
  have c := integral_add_compl w.1 (vacuum_integrable q)
  rw [←vacuum_on_links (X.lattice N).even] at c
  have o : 0 ≤ ∫ A in T i N, twistedGauge (P.tr.β i N) A * emptyRead A ∂linkMeasure (X.size N) :=
    integral_nonneg fun A => mul_nonneg (gauge_positive _ _) (empty_bound _).1
  refine ⟨?_,?_,fun R => ⟨?_,?_⟩⟩
  · unfold remaining
    exact (le_add_of_nonneg_left o).trans_eq c
  · unfold remaining
    linarith! only [g,c]
  · exact setIntegral_le_integral (spread_integrable (X.lattice N) _ _)
      (.of_forall (spread_nonneg (X.lattice N) _ _))
  refine (spread_mono (X.lattice N) _ (min_le_right r R)).trans ?_
  have e₀ : 0 ≤ spread (X.size N) (P.tr.β i N) r :=
    integral_nonneg (spread_nonneg (X.lattice N) _ _)
  have x := (z i s h _ (scarce_mono v (min_le_left _ _) w.2) (min r R)).trans
    ((mul_le_mul_of_nonneg_right k e₀).trans
    (mul_le_mul_of_nonneg_left (spread_mono (X.lattice N) _ (min_le_left r R)) (by norm_num)))
  have u₀ := integral_add_compl w.1 (spread_integrable (X.lattice N) (P.tr.β i N) (min r R))
  unfold retained
  unfold spread at x ⊢
  linarith! only [u₀,x]

end ExactContacts.Marked
