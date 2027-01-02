import SeedIntegral.Combined

/-! Integrate the pointwise decomposition and transfer the finite sum to every ordered derivative. The marked mass is paid on the exact edge fibers. -/
namespace XuGap.SeedIntegral
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open PhysicalWindows (Coordinate)
open OrderedLinks (ordered slots successive)
open Filter Topology
open Step17Source.Occupied.Marked ActualPhysicalWindowResidual851 ActualRatioEndpointEnvelope851
variable {m l n N P : ℕ} [NeZero l] [NeZero m]
    {o : ActualNativeFaceSelectorBall851.Site m}
    {g t D W M B T R K : ℝ} {β : ℂ}
    {Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ}
    {a : Config m → Coordinate (l*m) → ℝ}
    {V : Config m} {h : Fin n → Link m → Fin 3 → ℝ}
variable {I : Type} {O : NativeWindowRoster (Coordinate (l*m))}
    {D₀ : ℝ} (loc : I ↪ Coordinate (l*m))
variable {t₀ : ℝ}
    [Fintype I] [DecidableEq I] {Γ : Type} [Fintype Γ]
    (lab : Γ ↪ RatioLabel (Coordinate (l*m)) I)
    {x : RatioLabel (Coordinate (l*m)) I → ℝ}
variable {J : Type} [Fintype J] [DecidableEq J]
    {S : Set (I → ℝ)}
    (links : J ↪ Link (l*m)) (order : J × Fin 3 ≃ I) (s : Finset J)
    {E₀ L C : ℝ}
open MeasureTheory
open scoped ENNReal
open MovingIntegral (jet Limit)
variable {Out : Type} [Fintype Out] {F : Out → Config m → (I → ℝ) → ℂ}
open ObservedIntegral (Full)
variable {B₁ D₂ : ℝ}
open Guarded (Record picks fresh)
variable {d : ℕ} {Query : Type} (rows : Fin d → Record Query J)
open ObservedIntegral (uncut original factors pull)
open RareIntegral (grouped)
variable (old : Finset J)
variable (rawF : Out → Config m → (I → ℝ) → ℂ)
    (partF : picks rows → Out → Config m → (I → ℝ) → ℂ)
    {D' : ℝ}
variable (witness : Full loc lab links order s g V h β Y a O S rawF
      (Limit lab order old (β*(g:ℂ)^2) K R x n D B₁))
    (parts : Fibers loc lab links order s rows old partF V h g R β Y a O S x K D'
      (B₁*Real.exp 1))
    (split : ∀ᶠ w in 𝓝 (0:Fin n → ℝ), let Z := ordered (slots h) V 1 w
      ∀ i y, rawF i Z y = ∑ q, partF q i Z y)

omit [Fintype J] in
include parts split witness in
theorem combine :
    Combined loc lab links order s rows old rawF partF V h g R β Y a O S x K D D' B₁ := by
  have hi (q) (i) := (parts (fresh rows old q)).2.1
    (⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩,i)
  refine ⟨witness,parts,?_,?_⟩
  · intro i U Q
    have eq : ∀ᶠ w in 𝓝 (0:Fin n → ℝ), let Z := ordered (slots h) V 1 w
        U Z = ∑ q, Q q Z := by
      filter_upwards [split,eventually_all.mpr
        (fun q : picks rows => (parts (fresh rows old q)).1)] with w ew hw
      intro Z
      change uncut loc lab g β Y a O (rawF i) Z =
        ∑ q, uncut loc lab g β Y a O (partF q i) Z
      unfold uncut
      rw [← integral_finsetSum _ (fun q _ =>
        hw q (⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩,i))]
      apply integral_congr_ae
      filter_upwards with y
      dsimp only [Z]
      simp only [original,factors,ew i y,Finset.sum_mul,Finset.mul_sum]
    exact ⟨eq,RareIntegral.restore (f:=Q) (fun q => (hi q i).1) eq⟩
  · intro μ β₀ Q P w
    refine ⟨grouped lab order rows old μ (fun q i => ∫⁻ z, ENNReal.ofReal ‖jet Q β₀
      (pull loc lab links order s g V β Y a O (partF q i) (S:=S)) V h z‖)
      (fun E => (parts E).2.2.1),?_,RareIntegral.finite lab order rows old _ _ _ _ _ _ _ _⟩
    refine grouped lab order rows old μ (fun q i => ENNReal.ofReal ‖successive 1
      (uncut loc lab g β Y a O (partF q i)) h V‖) (fun E => ?_)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
    exact (parts E).2.2.2.1

end
end XuGap.SeedIntegral
#print axioms XuGap.SeedIntegral.combine
