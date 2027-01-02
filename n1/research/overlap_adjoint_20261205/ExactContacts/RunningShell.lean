import ExactContacts.PairShell
import ExactContacts.Outside

/-!
# Cutoff estimates on the original trajectory with both boundaries
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeGap LatticeGap.Xi ExactContacts.Marked ExactContacts.Radial
namespace ExactContacts.Curvature

variable {n : ℕ} [NeZero n] {β t c C : ℝ}

variable {q L : ℝ} {P : Programme}

theorem running (tr : Trajectory) (i : ℕ) : Tendsto (tr.β i) atTop atTop := by
  have a : Tendsto tr.a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tr.a_lim,.of_forall tr.a_pos⟩
  have b : Tendsto (fun N => Real.log (1/tr.a N)) atTop atTop := by
    simpa only [Function.comp_def,one_div] using
      Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp a)
  refine (b.atTop_mul_pos (by positivity : 0 < 3/Real.pi^2) (tr.β_run i)).congr' ?_
  filter_upwards [b.eventually (eventually_gt_atTop 0)] with N h
  exact mul_div_cancel₀ _ h.ne'

def rejected (X : Auxiliary P) (L : ℝ) (i N : ℕ) :=
  outside true (X.size N) (P.tr.β i N) L

theorem spread_out (X : Auxiliary P) (i N : ℕ) (L R : ℝ) :
    (∫ U in rejected X L i N, spreadDensity (P.tr.β i N) R U ∂linkMeasure (X.size N)) ≤
      2 * removed true (X.size N) (P.tr.β i N) L := by
  rw [removed,←integral_const_mul]
  refine setIntegral_mono_ae (spread_integrable (X.lattice N) _ _).integrableOn
    ((bare_int _ _).const_mul _).integrableOn (.of_forall fun U => ?_)
  exact (spread_sector (X.lattice N) _ _ _).trans
    (mul_le_mul_of_nonneg_left (sector_bare _ U) (by norm_num))

theorem spread_tails (p : 0 < q) (h : pair_test q 2 L) (X : Auxiliary P) :
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, 0 < C ∧
      ∀ᶠ i in atTop, ∀ᶠ N in atTop, ∀ R : ℝ,
      (∫ U in rejected X L i N, spreadDensity (P.tr.β i N) R U ∂linkMeasure (X.size N)) ≤
        q^((X.size N)^4)*(C * spread (X.size N) (P.tr.β i N) r) := by
  have a : X.f ≠ 0 := fun z => X.f_int (by simp [z])
  have b : X.g ≠ 0 := fun z => X.g_int (by simp [z])
  obtain ⟨r,l,C,c,v⟩ := fixed_spread (original_profiles X)
  refine ⟨r,l,C,c,?_⟩
  filter_upwards [P.tr.side_lim.eventually_ge_atTop (2*X.d)] with i s
  filter_upwards [running_ceiling X i,(running P.tr i).eventually_ge_atTop 1,
    h (original_profiles X) a b] with N k g t
  intro R
  have u : 0 ≤ removed true (X.size N) (P.tr.β i N) L := integral_nonneg (bare_nonneg _ _)
  exact (spread_out X i N L R).trans ((mul_le_mul_of_nonneg_right
    (le_self_pow₀ (by norm_num) (pow_ne_zero 4 (NeZero.ne (X.size N)))) u).trans
    ((t i s g k true).trans (mul_le_mul_of_nonneg_left (v i s N) (by positivity))))

end ExactContacts.Curvature
