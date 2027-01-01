import TargetReconstruction.FluxInputs.JumpContinue
import TargetReconstruction.FluxInputs.JumpEstimate
open Complex MeasureTheory Filter Set Paper Function
open scoped Topology ContDiff
noncomputable section
namespace TargetReconstruction.Flux.Jump
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {T : Theory V} {k : ℕ}

/-- The plateau approximation and the uniform spatial estimates give the required jump. -/
theorem uniform {J : Fin 4 → V} {D : V →ₗ[ℂ] V} {b : X → ℝ} {τ ρ r : ℝ}
    (H : Data o G T J D b τ ρ r) (i : Fin k) (u : Fin k → V)
    {K : Set (P k)} (hk : IsCompact K) (ht : K ⊆ tube k)
    (hr : ∀ p ∈ K, ∃ y : Space, ‖y‖ ≤ ρ ∧ p i = fun μ => (y μ : ℂ)) :
    ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε < ε₀ → ∀ p ∈ K, ∀ s : ℝ, |s| ≤ τ →
      ‖slice o T (J 3) i u p s b ε - slice o T (J 3) i u p s b (-ε) -
        T.continued (update u i (D (u i))) p‖ ≤ C * ε := by
  obtain ⟨d,hd,hroom⟩ := thickness (i:=i) hk ht (fun p hp => by
    obtain ⟨y,_,hi⟩ := hr p hp
    exact ⟨y,hi⟩) τ
  have hb : ∀ p ∈ K, ∀ s ∈ Icc (-τ) τ, ∃ y, Band i p s τ ρ (d/2) y := by
    intro p hp s hs
    obtain ⟨y,hy,hi⟩ := hr p hp
    exact ⟨y,hy,hi,abs_le.mpr hs,ht hp,fun t h => hroom p hp s hs t (by linarith)⟩
  choose M hM using spatial_estimate H i u hk hb
  refine ⟨2 + ∑ a : Fin 3, M a.castSucc, d/4, by positivity, ?_⟩
  intro e ep he p hp s hs
  obtain ⟨y,B⟩ := hb p hp s (abs_le.mp hs)
  have es : 2 * e ≤ d/2 := by linarith
  have c : ∀ t : ℝ, |t| ≤ 2*e → t ≠ 0 → ContinuousAt (slice o T (J 3) i u p s b) t :=
    fun t ht hn => slice_cont B.hi H.smooth.continuous H.compact hn (B.room t (ht.trans es) I arc_I) H.W
  obtain ⟨l,L,h⟩ := approximate ep c ep
  have eq := expand_flux H B u L es ep
  let f := fun a : Fin 3 => -I * total o T (J a.castSucc) i u p s l (db b a.castSucc) I
  have bound : ‖∑ a, f a‖ ≤ (∑ a : Fin 3, M a.castSucc) * e := by
    rw [Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
      hM a.castSucc p hp s (abs_le.mp hs) e ep es l L)
  rw [← eq, add_mul, two_mul]
  convert (norm_add_le _ _).trans (add_le_add h bound) using 2
  all_goals first | rfl | (unfold f; abel)

end TargetReconstruction.Flux.Jump

namespace TargetReconstruction.Flux

/-- The exchange extension and the smooth Euclidean flux law imply the uniform jump estimate. -/
theorem jumpNode_of : ExchangeNode → JumpNode := by
  intro h V _ _ o G E T W R C J D odd _ B τ ρ r b _ _ sep cb kb hb k i u K hk ht hr
  have H : Jump.Data o G T J D b τ ρ r := ⟨h,E,W,R,C,odd,B,cb,kb,hb,sep⟩
  obtain ⟨M,d,hd,hm⟩ := Jump.uniform H i u hk ht hr
  refine ⟨M,d,hd,fun e ep he p hp s hs => ?_⟩
  obtain ⟨y,_,hi⟩ := hr p hp
  rw [← Jump.endpoint o T (J 3) b i u hi s ep]
  exact hm e ep he p hp s hs

end TargetReconstruction.Flux
end

