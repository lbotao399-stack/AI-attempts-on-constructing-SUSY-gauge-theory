import SeedIntegral.Mixed

/-! Support identities on the same configuration, before integration and before any summation over branches. -/
namespace XuGap.SeedIntegral
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open PhysicalWindows (Coordinate)
open OrderedLinks (ordered slots)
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
open MovingWindows (blocks)
variable {Out : Type} [Fintype Out] {F : Out → Config m → (I → ℝ) → ℂ}
open HeldChart (basepoint)
variable {B₁ D₂ : ℝ}
open ProtectedIntegral (Plan Coefficient shield)
open Guarded (Record)
variable {d : ℕ} {Query Seed : Type} (p : Plan s (Fin d)) (blocked : Seed → Finset Query)
    (rows : Fin d → Record Query J) {cap : Fin d → ℝ} {coeff : Out → Coefficient p}
variable (old : Finset J) (A₀ : Config m → (I → ℝ) → ℂ)
    (hr : 0 < R)
variable (drop : Fin d → Finset J)
    (plateau : ∀ᶠ w in 𝓝 (0:Fin n → ℝ), let Z := ordered (slots h) V 1 w
      ∀ y, A₀ Z y ≠ 0 → ∀ i, ∀ j ∈ p.uses i, j ∈ drop i →
        ProtectedIntegral.cutoff (p.width i) t (basepoint order Z (blocks Y a O loc order) g y j) = 1)

omit [Fintype J] [Fintype Out] [DecidableEq I] in
include plateau in
theorem unchanged (coeff : Out → Coefficient p) :
    ∀ᶠ w in 𝓝 (0:Fin n → ℝ), let Z := ordered (slots h) V 1 w
      ∀ k y, mixed loc links order s p A₀ drop g t Y a O coeff k Z y =
        raw loc links order s p A₀ g t Y a O coeff k Z y := by
  filter_upwards [keep loc order s p A₀ drop plateau] with w ew
  intro Z k y
  unfold mixed raw join ProtectedIntegral.insertion ProtectedIntegral.assemble
  by_cases nz : A₀ Z y = 0
  · simp [nz]
  · apply congrArg (A₀ Z y * ·)
    apply Finset.prod_congr rfl
    intro i _
    have v : remaining s p drop t i (basepoint order Z (blocks Y a O loc order) g y) =
        shield p t i (basepoint order Z (blocks Y a O loc order) g y) := ew y nz i
    rw [v]

omit [Fintype J] [Fintype Out] [DecidableEq I] in
include plateau in
theorem unchanged_branch (coeff : Out → Coefficient p) (R : ℝ) :
    ∀ᶠ w in 𝓝 (0:Fin n → ℝ), let Z := ordered (slots h) V 1 w
      ∀ q k y, mixedBranch loc links order s p blocked rows A₀ drop g t R Y a O coeff q k Z y =
        branch loc links order s p blocked rows A₀ g t R Y a O coeff q k Z y := by
  filter_upwards [keep loc order s p A₀ drop plateau] with w ew
  intro Z q k y
  unfold mixedBranch branch join RareIntegral.insertion RareIntegral.selected
  by_cases nz : A₀ Z y = 0
  · simp [nz]
  · apply congrArg (A₀ Z y * ·)
    apply Finset.prod_congr rfl
    intro i _
    have v : remaining s p drop t i (basepoint order Z (blocks Y a O loc order) g y) =
        shield p t i (basepoint order Z (blocks Y a O loc order) g y) := ew y nz i
    rw [v]

end
end XuGap.SeedIntegral
#print axioms XuGap.SeedIntegral.unchanged
#print axioms XuGap.SeedIntegral.unchanged_branch
