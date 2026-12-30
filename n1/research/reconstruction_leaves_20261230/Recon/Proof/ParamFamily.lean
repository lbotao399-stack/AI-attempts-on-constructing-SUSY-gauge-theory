import Recon.Proof.ParamFamilyBound

/-! # The node `ParamFamily`: `x ↦ B(p) ∫ h(d) e^{m_x(d, p) + c_x(p)} dd` is a continuous family of Schwartz functions -/

noncomputable section

open scoped ContDiff SchwartzMap Topology
open MeasureTheory Filter Complex

namespace Recon.Fixed
open Param

theorem paramFamily : ParamFamily := by
  classical
  intro V W _ _ _ _ _ _ _ _ μ _ X _ S B h m c hB hh hs hm hc inj hC
  have gh : Good (tsupport h) h := ⟨hh, subset_rfl⟩
  have hK : IsCompact (tsupport h) := hs
  let G : X → V → ℂ := fun x => F μ (m x) (c x) h
  have cG (x : X) : ContDiff ℝ ∞ (G x) := F_contDiff μ hK _ _ gh
  /- The bound of the exponent holds on the closed support of `B`. -/
  have hC' : ∀ x₀ ∈ S, ∃ C : ℝ, ∀ᶠ x in 𝓝[S] x₀, ∀ d ∈ tsupport h, ∀ p ∈ tsupport B, (m x d p + c x p).re ≤ C := fun x₀ hx => by
    obtain ⟨C, h1⟩ := hC x₀ hx
    refine ⟨C, h1.mono fun x h2 d hd => ?_⟩
    have cl : IsClosed {p : V | (m x d p + c x p).re ≤ C} :=
      isClosed_le (continuous_re.comp ((m x d).continuous.add (c x).continuous)) continuous_const
    exact closure_minimal (h2 d hd) cl
  have ex : ∀ x, ∃ f : 𝓢(V, ℂ), x ∈ S → ∀ p, f p = B p * G x p := fun x => by
    by_cases hx : x ∈ S
    swap
    · exact ⟨0, fun h => absurd h hx⟩
    obtain ⟨C, h1⟩ := hC' x hx
    refine ⟨⟨fun p => B p * G x p, hB.1.mul (cG x), fun k n => ?_⟩, fun _ p => rfl⟩
    obtain ⟨D, -, b, h2⟩ := cut_bound hB k n
    choose M M0 hM using fun i => bdd_one μ hK (inj x hx) (h1.self_of_nhdsWithin hx) (k + b) i gh
    refine ⟨_, h2 (G x) (cG x) (∑ i ∈ Finset.range (n + 1), M i) (Finset.sum_nonneg fun i _ => M0 i) fun i hi p hp => ?_⟩
    exact (hM i p hp).trans (Finset.single_le_sum (fun i _ => M0 i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
  choose E hE using ex
  refine ⟨E, fun x₀ hx => ?_, hE⟩
  obtain ⟨C, h1⟩ := hC' x₀ hx
  refine ((schwartz_withSeminorms ℂ V ℂ).tendsto_nhds E (E x₀)).mpr fun ⟨k, n⟩ ε hε => ?_
  obtain ⟨D, D0, b, h2⟩ := cut_bound hB k n
  choose η η0 hη hN using fun i => nul μ hK (hm x₀ hx) (hc x₀ hx) (inj x₀ hx) h1 (h1.self_of_nhdsWithin hx) (k + b) i gh
  have h0 : Tendsto (fun x => D * ∑ i ∈ Finset.range (n + 1), η i x) (𝓝[S] x₀) (𝓝 0) := by
    simpa using (tendsto_finset_sum (Finset.range (n + 1)) fun i _ => hη i).const_mul D
  filter_upwards [h0.eventually_lt_const hε, self_mem_nhdsWithin, (Finset.range (n + 1)).eventually_all.mpr fun i _ => hN i] with x h3 hxS h4
  have s0 : 0 ≤ ∑ i ∈ Finset.range (n + 1), η i x := Finset.sum_nonneg fun i _ => η0 i x
  refine (SchwartzMap.seminorm_le_bound ℂ k n (E x - E x₀) (mul_nonneg D0 s0) fun p => ?_).trans_lt h3
  have e : (⇑(E x - E x₀) : V → ℂ) = fun p => B p * (G x p - G x₀ p) := funext fun p => by
    rw [SchwartzMap.sub_apply, hE x hxS, hE x₀ hx, mul_sub]
  rw [e]
  refine h2 _ ((cG x).sub (cG x₀)) _ s0 (fun i hi p hp => ?_) p
  exact (h4 i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) p hp).trans
    (Finset.single_le_sum (f := fun i => η i x) (fun i _ => η0 i x) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))

example : ParamFamily := paramFamily

end Recon.Fixed
