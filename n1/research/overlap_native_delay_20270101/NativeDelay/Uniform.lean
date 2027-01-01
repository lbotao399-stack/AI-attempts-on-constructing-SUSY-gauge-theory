import NativeDelay.Choice

/-! Exactly characterize the uniform price after a single ordered delay for a countable query family. No thinning of the cutoff sequence. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open NativeFlow
open NativeBound
namespace NativeDelay

variable {tr : Trajectory} {ι : Type} {s : ℕ → ℕ → Prop}
  {w : ι → ℝ} {f : ι → ℕ → ℕ → ℝ} {i N : ℕ}
variable {code : ι → ℕ} {δ : Delay}

theorem Ready.cost (a : Ready tr s w f code i N) {z : ι} (c : code z ≤ i)
    {ε : ℝ} (e : slack i ≤ ε) (p : s i N) : f z i N ≤ tr.a N ^ (w z - ε) :=
  (a.2 z c p).trans (Real.rpow_le_rpow_of_exponent_ge
    (tr.a_pos N) a.1 (sub_le_sub_left e _))

theorem uniform_of_ready (h : ∀ i, δ.first ≤ i → Fine tr s w f i)
    (a : ∀ i N, δ.keep s i N → Ready tr s w f code i N) :
    Uniform tr (δ.keep s) w f := by
  intro z ε p
  have v (i : ℕ) : ∃ C : ℝ, ∀ N, δ.keep s i N → f z i N ≤ C * tr.a N ^ (w z - ε) := by
    by_cases g : δ.first ≤ i
    · obtain ⟨C,_,b⟩ := (h i g).constant z p
      exact ⟨C,fun N t => b N t.1⟩
    exact ⟨0,fun _ t => (g t.2.1).elim⟩
  choose M b using v
  have u : ∀ᶠ i in atTop, code z ≤ i ∧ slack i < ε :=
    (eventually_ge_atTop _).and (slack_lim.eventually (gt_mem_nhds p))
  obtain ⟨m,y⟩ := eventually_atTop.mp u
  obtain ⟨C,k⟩ := ((finite_Iio m).image M).bddAbove
  refine ⟨max 1 C,zero_le_one.trans (le_max_left _ _),fun i N t => ?_⟩
  rcases lt_or_ge i m with q|q
  · exact (b i N t).trans (mul_le_mul_of_nonneg_right
      ((k (mem_image_of_mem _ q)).trans (le_max_right _ _)) (Real.rpow_nonneg (tr.a_pos _).le _))
  · exact ((a i N t).cost (y i q).1 (y i q).2.le t.1).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg (tr.a_pos _).le _) (le_max_left _ _))

theorem Uniform.fine (a : Uniform tr (δ.keep s) w f) :
    ∀ᶠ i in atTop, Fine tr s w f i := by
  filter_upwards [eventually_ge_atTop δ.first] with i hi
  apply Fine.of_bound
  intro z ε p
  obtain ⟨C,_,b⟩ := a z ε p
  refine ⟨C,?_⟩
  filter_upwards [eventually_ge_atTop (δ.cutoff i)] with N h
  exact fun t => b i N ⟨t,hi,h⟩

theorem delay_iff [Countable ι] :
    (∃ δ : Delay, Uniform tr (δ.keep s) w f) ↔ ∀ᶠ i in atTop, Fine tr s w f i := by
  refine ⟨fun ⟨_,b⟩ => b.fine,fun h => ?_⟩
  obtain ⟨_,c⟩ := Countable.exists_injective_nat ι
  obtain ⟨δ,a,b⟩ := choose_delay h c
  exact ⟨δ,uniform_of_ready a b⟩

end NativeDelay

#print axioms NativeDelay.Ready.cost
#print axioms NativeDelay.uniform_of_ready
#print axioms NativeDelay.Uniform.fine
#print axioms NativeDelay.delay_iff
