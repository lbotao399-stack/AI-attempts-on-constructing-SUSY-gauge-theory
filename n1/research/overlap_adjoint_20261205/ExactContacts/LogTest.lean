import ExactContacts.LogEscape
import LinkVolume.FiniteTest

/-!
# Equivalence of the logarithmically restricted paths with the original one-period tests
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Volume

open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 LatticeGap
open SeaDisk BoundaryWords ThermalWords TwistedVacuum PairedWords
open LatticeDag.BoundsSplit LatticeDag.Ordered LinkVolume
variable {tr : Trajectory} {i N j k m b : ℕ}

def Test (tr : Trajectory) (i : ℕ) (F : ℕ → ℕ → ℂ) : Prop :=
  ∀ f : ℕ → ℕ, Tendsto f atTop atTop →
    Vanishing tr i (fun N => middle tr i N * 2^(f N+1)) →
    ∃ b : ℕ, ∀ᶠ N in atTop,
      let j := 2^(f N+1)
      (F N j).re ≤ (j.factorial:ℝ)*(scale tr N^b)^j

theorem path_iff (tr : Trajectory) (i : ℕ) :
    Test tr i (original tr i) ↔ Dyadic tr i := by
  obtain ⟨_,u,_⟩ := SeaDisk.equivalence tr i
  constructor
  · intro p
    apply u.mpr
    apply Late.controls
    by_contra h
    obtain ⟨f,g,e,t⟩ := log_escape h
    obtain ⟨b,a⟩ := p f g e
    apply not_eventually.mpr (t b)
    filter_upwards [a,raw_index (thin_iff.mp (forget_log (thin_iff.mpr e)))] with N w q
    intro _
    simpa only [q.2,LinkVolume.original] using w
  exact fun h f _ e => thin_moment h f (thin_iff.mp (forget_log (thin_iff.mpr e)))

theorem test_transport {F G : ℕ → ℕ → ℂ} (a : Test tr i F)
    (e : ∀ᶠ N in atTop, ∀ j ≤ pairCount (tr.size i N),
      ‖G N j - F N j‖ ≤ (j.factorial:ℝ)) :
    Test tr i G := by
  intro f g t
  obtain ⟨b,h⟩ := a f g t
  refine ⟨b+1,?_⟩
  filter_upwards [h,e,raw_small (thin_iff.mp (forget_log (thin_iff.mpr t))),scale_ge tr 2]
    with N u p r w
  let j := 2^(f N+1)
  change (F N j).re ≤ (j.factorial:ℝ)*(scale tr N^b)^j at u
  change (G N j).re ≤ (j.factorial:ℝ)*(scale tr N^(b+1))^j
  have q : 1 ≤ scale tr N := by linarith
  have v := (Complex.re_le_norm _).trans (p j r.le)
  rw [Complex.sub_re] at v
  have l := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) j.factorial)
    (one_le_pow₀ (one_le_pow₀ q (n:=b)) (n:=j))
  have x : 2 ≤ scale tr N ^ j := w.trans (le_self_pow₀ q (by unfold j; positivity))
  rw [pow_succ,mul_pow,← mul_assoc]
  exact le_trans (by linarith : (G N j).re ≤ (j.factorial:ℝ)*(scale tr N^b)^j*2)
    (mul_le_mul_of_nonneg_left x ((Nat.cast_nonneg _).trans l))

theorem table_iff {F : ℕ → ℕ → ℂ}
    (e : ∀ᶠ N in atTop, ∀ j ≤ pairCount (tr.size i N),
      ‖F N j - original tr i N j‖ ≤ (j.factorial:ℝ)) :
    Test tr i F ↔ Dyadic tr i := by
  refine Iff.trans ⟨fun h => test_transport h ?_,fun h => test_transport h e⟩ (path_iff tr i)
  filter_upwards [e] with N a
  exact fun j q => (norm_sub_rev _ _).le.trans (a j q)

theorem cut_iff (tr : Trajectory) (i : ℕ) :
    Test tr i (cutTable tr i) ↔ Dyadic tr i := by
  apply table_iff
  filter_upwards [compare_table tr i] with N h
  exact fun j q => (h j q).trans (by exact_mod_cast Nat.factorial_pos j)

end ExactContacts.Volume
