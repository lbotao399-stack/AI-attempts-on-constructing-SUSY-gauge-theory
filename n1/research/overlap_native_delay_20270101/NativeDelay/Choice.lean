import NativeDelay.Scale

/-! One cutoff onset for all queries in the current finite prefix. Its size may depend on the period. -/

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

structure Delay where
  first : ℕ
  cutoff : ℕ → ℕ

def Delay.keep (δ : Delay) (s : ℕ → ℕ → Prop) (i N : ℕ) :=
  s i N ∧ δ.first ≤ i ∧ δ.cutoff i ≤ N

def slack (i : ℕ) : ℝ := 1 / ((i:ℝ)+1)

theorem slack_pos (i : ℕ) : 0 < slack i := by unfold slack; positivity

theorem slack_lim : Tendsto slack atTop (𝓝 0) :=
  (show Tendsto (fun i : ℕ => (i:ℝ)+1) atTop atTop from
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop).const_div_atTop 1

def Ready (tr : Trajectory) {ι : Type} (s : ℕ → ℕ → Prop)
    (w : ι → ℝ) (f : ι → ℕ → ℕ → ℝ) (code : ι → ℕ) (i N : ℕ) :=
  tr.a N ≤ 1 ∧ ∀ z, code z ≤ i → s i N → f z i N ≤ tr.a N ^ (w z - slack i)

variable {tr : Trajectory} {ι : Type} {s : ℕ → ℕ → Prop}
  {w : ι → ℝ} {f : ι → ℕ → ℕ → ℝ} {i N : ℕ}
variable {code : ι → ℕ} {δ : Delay}

theorem Fine.ready (a : Fine tr s w f i) (c : Injective code) :
    ∀ᶠ N in atTop, Ready tr s w f code i N := by
  have H : (code ⁻¹' Iic i).Finite := (finite_Iic i).preimage c.injOn
  have p : ∀ᶠ N in atTop, ∀ z ∈ code ⁻¹' Iic i,
      s i N → f z i N ≤ tr.a N ^ (w z - slack i) :=
    (eventually_all_finite H).mpr fun z _ => a z _ (slack_pos i)
  filter_upwards [p,tr.a_lim.eventually (gt_mem_nhds zero_lt_one)] with N t u
  exact ⟨le_of_lt u,t⟩

theorem choose_delay (a : ∀ᶠ i in atTop, Fine tr s w f i) (c : Injective code) :
    ∃ δ : Delay, (∀ i, δ.first ≤ i → Fine tr s w f i) ∧
      ∀ i N, δ.keep s i N → Ready tr s w f code i N := by
  obtain ⟨r,g⟩ := eventually_atTop.mp a
  have v (i : ℕ) : ∃ k, ∀ N ≥ k, r ≤ i → Ready tr s w f code i N := by
    by_cases h : r ≤ i
    · obtain ⟨k,t⟩ := eventually_atTop.mp ((g i h).ready c)
      exact ⟨k,fun N b _ => t N b⟩
    exact ⟨0,fun _ _ e => (h e).elim⟩
  choose b t using v
  exact ⟨⟨r,b⟩,g,fun i N h => t i N h.2.2 h.2.1⟩

end NativeDelay

#print axioms NativeDelay.slack_pos
#print axioms NativeDelay.slack_lim
#print axioms NativeDelay.Fine.ready
#print axioms NativeDelay.choose_delay
