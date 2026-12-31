import TargetReconstruction.FluxInputs.LatticeEstimate
import TargetReconstruction.FluxInputs.LatticeConsequences

/-! The lattice estimate for the vacuum anticommutator and its consequences. -/

namespace TargetReconstruction.Flux.Lattice
open Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 400000

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {Ω : T.domain} {J : V} {D : V →ₗ[ℂ] V}


/-- A normalized time profile fixes the real row total and the constants for every spatial cutoff. -/
theorem estimate (W : Wightman o T) (R : Regular T) (hj : o.par J = -J)
    (hd : Commutes o T J D) (hΩ : (Ω:T.H) = T.vacuum)
    {t : ℝ → ℝ} (ht : ContDiff ℝ ∞ t) (st : HasCompactSupport t) (it : ∫ s, t s = 1) :
    (number T (D (o.star J))).im = 0 ∧
    ∃ (C A : ℝ) (k : ℕ), 0 ≤ C ∧ 0 ≤ A ∧
      ∀ (c : X → ℝ), ContDiff ℝ ∞ c → HasCompactSupport c →
        ∀ q : Z → ℝ, (Function.support q).Finite → Bound c q A k →
        ∀ h : Test, (∀ x, h x = (t (x 3) : ℂ) * (c (space x) : ℂ)) →
        size o T Ω J h ≤ 2 * (number T (D (o.star J))).re * mass c + C * ∑ᶠ m, q m ^ 2 := by
  obtain ⟨τ,hτ,bt⟩ := radius st
  obtain ⟨g,sg,hg⟩ := profile ht st smooth compact
  obtain ⟨ρ,hρ,bg⟩ := radius sg
  obtain ⟨N,hN⟩ := exists_nat_gt (τ + 6*ρ)
  have hn : 4*ρ ≤ N := by linarith
  have ht' := total W hΩ hj hd hτ bt it hρ bg hg (N := N) (by linarith)
  refine ⟨ht' ▸ total_real W hΩ J g N, ?_⟩
  let A := (N : ℝ) + 1
  have ha : 1 ≤ A := by unfold A; simp
  have ha' : 0 ≤ A := zero_le_one.trans ha
  have hn' : (N : ℝ) ≤ A := by unfold A; linarith
  have hr : ρ ≤ A := by linarith
  obtain ⟨B,k,hB,hk,hb⟩ := piece_bound R o Ω J sg ha (fun x hx => (bg x hx).trans hr)
  refine ⟨2 * (box N).card * (size o T Ω J g * A^2 + B), A, k, by unfold size; positivity, ha', ?_⟩
  intro c hc sc q sq h f hf
  obtain ⟨l,hl,hs,hq⟩ := box_exists sc sq N
  have hv : Function.support (fun m => c (pt m)^2) ⊆ (box l : Set Z) := by
    intro m hm
    exact mem_box.mpr (hl _ (fun e => hm (by simp [e])))
  have rg (x : Space) : g x = conj (g x) := by rw [hg, conj_ofReal]
  have u := main_bound W hΩ hj rg bg hn ht' hc ha' hn' hk h (box l) hs
  have v := rem_bound W hΩ hj rg bg hn sg hc hB (hb hc h) (box l)
  rw [decompose hg sg hc hf hl, mass, finsum_eq_sum_of_support_subset _ hv,
    finsum_eq_sum_of_support_subset _ hq]
  refine (split_size W Ω J _ _).trans ((mul_le_mul_of_nonneg_left (add_le_add u v)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_)
  ring

end
end TargetReconstruction.Flux.Lattice

namespace TargetReconstruction.Flux
open Lattice

/-- The squared vacuum norms are controlled by the variation number and local cutoff derivatives. -/
theorem latticeNode : LatticeNode := by
  intro V _ _ o T W R J D hj hd Ω hΩ
  obtain ⟨t,ht,st,it⟩ := time_exists
  exact ⟨(estimate W R hj hd hΩ ht st it).1,
    fun _ hu su iu => (estimate W R hj hd hΩ hu su iu).2⟩

end TargetReconstruction.Flux

