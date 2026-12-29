import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite scalar tests on the actual spectral space

The matrix inequality is on arbitrary finite linear combinations.
Individual matrix elements need not be tested with a common onset.
-/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.EnergyPair

variable {W H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def linearWord (v : W → H) (a : W →₀ ℂ) : H :=
  a.sum (fun i z => z • v i)

def testMatrix (M : W → W → ℂ) (a b : W →₀ ℂ) : ℂ :=
  a.sum (fun i z => conj z * b.sum (fun j w => w * M i j))

theorem words_span (v : W → H) {x : H} :
    x ∈ Submodule.span ℂ (range v) ↔ ∃ a : W →₀ ℂ, linearWord v a = x :=
  Finsupp.mem_span_range_iff_exists_finsupp

theorem test_identity (v : W → H) (T : H →L[ℂ] H) (a b : W →₀ ℂ) :
    testMatrix (fun i j => ⟪v i,T (v j)⟫_ℂ) a b =
      ⟪linearWord v a,T (linearWord v b)⟫_ℂ := by
  simp only [linearWord,testMatrix,Finsupp.sum,map_sum,map_smul,sum_inner,inner_smul_left]
  simp only [inner_sum,inner_smul_right]

/-- At each finite pair of coefficient lists, the increasingly accurate
scalar tests must obey the same inequality up to any fixed slack. -/
def finiteBounds (M : W → W → ℂ) (G : ℕ → W → W → ℂ) (b : ℝ) : Prop :=
  0 ≤ b ∧ ∀ a c : W →₀ ℂ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    ‖testMatrix M a c‖^2 ≤
      b^2 * (testMatrix (G n) a a).re * (testMatrix (G n) c c).re + ε

theorem slack_iff {A : ℕ → ℝ} {u v : ℝ} (lim : Tendsto A atTop (𝓝 v)) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, u ≤ A n + ε) ↔ u ≤ v := by
  constructor
  · intro h
    by_contra! hn
    obtain ⟨s,hvs,hsu⟩ := exists_between hn
    obtain ⟨n,h1,h2⟩ := ((lim.eventually (gt_mem_nhds hvs)).and
      (h (u-s) (sub_pos.mpr hsu))).exists
    change A n < s at h1
    linarith
  · intro h ε he
    filter_upwards [lim.eventually (lt_mem_nhds (show v-ε < v by linarith))] with n hn
    change v-ε < A n at hn
    linarith

theorem span_criterion {M : W → W → ℂ} {G : ℕ → W → W → ℂ} {b : ℝ}
    {v : W → H} {T U : H →L[ℂ] H}
    (pair : ∀ i j, M i j = ⟪v i,T (v j)⟫_ℂ)
    (limit : ∀ a : W →₀ ℂ, Tendsto (fun n => (testMatrix (G n) a a).re)
      atTop (𝓝 (‖U (linearWord v a)‖^2))) :
    finiteBounds M G b ↔ 0 ≤ b ∧ ∀ x ∈ Submodule.span ℂ (range v),
      ∀ y ∈ Submodule.span ℂ (range v), ‖⟪x,T y⟫_ℂ‖ ≤ ‖U x‖ * (b * ‖U y‖) := by
  have eq (a c : W →₀ ℂ) :
      testMatrix M a c = ⟪linearWord v a,T (linearWord v c)⟫_ℂ := by
    rw [show M = _ from funext fun i => funext (pair i),test_identity]
  have rule (hb : 0 ≤ b) (a c : W →₀ ℂ) :
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ‖testMatrix M a c‖^2 ≤
        b^2 * (testMatrix (G n) a a).re * (testMatrix (G n) c c).re + ε) ↔
      ‖⟪linearWord v a,T (linearWord v c)⟫_ℂ‖ ≤
        ‖U (linearWord v a)‖ * (b * ‖U (linearWord v c)‖) := by
    rw [eq,slack_iff (((limit a).const_mul (b^2)).mul (limit c))]
    rw [show b^2 * ‖U (linearWord v a)‖^2 * ‖U (linearWord v c)‖^2 =
      (‖U (linearWord v a)‖ * (b * ‖U (linearWord v c)‖))^2 by ring]
    exact sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (mul_nonneg hb (norm_nonneg _)))
  constructor
  · rintro ⟨hb,h⟩
    refine ⟨hb,?_⟩
    intro x hx y hy
    obtain ⟨a,rfl⟩ := (words_span v).mp hx
    obtain ⟨c,rfl⟩ := (words_span v).mp hy
    exact (rule hb a c).mp (h a c)
  · rintro ⟨hb,h⟩
    exact ⟨hb,fun a c => (rule hb a c).mpr (h _ ((words_span v).mpr ⟨a,rfl⟩)
      _ ((words_span v).mpr ⟨c,rfl⟩))⟩

#print axioms XuGap.EnergyPair.linearWord
#print axioms XuGap.EnergyPair.testMatrix
#print axioms XuGap.EnergyPair.words_span
#print axioms XuGap.EnergyPair.test_identity
#print axioms XuGap.EnergyPair.finiteBounds
#print axioms XuGap.EnergyPair.slack_iff
#print axioms XuGap.EnergyPair.span_criterion

end XuGap.EnergyPair
