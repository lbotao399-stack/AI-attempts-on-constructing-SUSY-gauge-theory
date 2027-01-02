import SeedIntegral.Change

/-! Whole-space transfer of equality, integrability and both ordered jet bounds on one common neighborhood. -/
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
open MovingWindows (restricted)
open MeasureTheory
open scoped ENNReal
open MovingIntegral (jet)
variable {Out : Type} [Fintype Out] {F : Out → Config m → (I → ℝ) → ℂ}
open ObservedIntegral (Full)
variable {B₁ D₂ : ℝ}
open ObservedIntegral (uncut pull)
variable {G : Out → Config m → (I → ℝ) → ℂ} {bound : ℝ≥0∞}
    (same : ∀ᶠ w in 𝓝 (0:Fin n → ℝ), let Z := ordered (slots h) V 1 w
      ∀ i y, G i Z y = F i Z y)

omit [Fintype J] in
include same in
theorem transport (f : Full loc lab links order s g V h β Y a O S F bound) :
    Full loc lab links order s g V h β Y a O S G bound := by
  have e := original_eq loc lab same g β Y a O
  have eq (i : Out) :
      ∀ᶠ w in 𝓝 (0:Fin n → ℝ), let Z := ordered (slots h) V 1 w
        uncut loc lab g β Y a O (G i) Z = uncut loc lab g β Y a O (F i) Z := by
    filter_upwards [e] with w hw
    intro Z
    unfold uncut
    rw [hw i]
  have u (i : Out) := ObservedIntegral.along (f := uncut loc lab g β Y a O (G i))
    (g := uncut loc lab g β Y a O (F i)) (eq i) (f.2.1 i).1
  have j (i : Out) :
      jet (restricted Y O loc V)⁻¹ (β*(g:ℂ)^2)
        (pull loc lab links order s g V β Y a O (G i) (S:=S)) V h =
      jet (restricted Y O loc V)⁻¹ (β*(g:ℂ)^2)
        (pull loc lab links order s g V β Y a O (F i) (S:=S)) V h := by
    unfold jet
    simp_rw [pull_eq loc lab links order s same g β Y a O i]
  refine ⟨?_,fun i => ⟨(u i).1,?_⟩,?_,?_,f.2.2.2.2⟩
  · filter_upwards [e,f.1] with w hw he
    intro Z i
    rw [hw i]
    exact he i
  · rw [j i,(u i).2]
    exact (f.2.1 i).2
  · simp_rw [j]
    exact f.2.2.1
  · simp_rw [fun i => (u i).2]
    exact f.2.2.2.1

end
end XuGap.SeedIntegral
#print axioms XuGap.SeedIntegral.transport
