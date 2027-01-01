import ObservedIntegral.Support

/-! Differentiate the unmasked moving integral. Use the tail event at the center only, keeping the exact physical density and one joint marginal. -/
namespace XuGap.ObservedIntegral
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open ActualStoredFaceSelectorPrice851 (anchor)
open ColumnWeights (project)
open PhysicalWindows (Coordinate cell distance roster radius)
open LocalRows (tau)
open SourceWeights (moment)
open WeightedWindows (windowRate shell budget)
open OrderedLinks (Actual ordered slots evaluate regular successive)
open WickJets (priced)
open Matrix Filter Topology
open Step17Source.Occupied.Marked ActualPhysicalWindowResidual851 ActualRatioEndpointEnvelope851
open RatioSupport (uniform separation start)
open scoped ContDiff
variable {m l n N P : ℕ} [NeZero l] [NeZero m]
    {o : ActualNativeFaceSelectorBall851.Site m}
    {g g₀ c t D W ρ μ M B T R K : ℝ} {β : ℂ}
    {Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ}
    {a : Config m → Coordinate (l*m) → ℝ}
    {V : Config m} {h : Fin n → Link m → Fin 3 → ℝ}
variable {I : Type} {O : NativeWindowRoster (Coordinate (l*m))}
    {σ α D₀ : ℝ} (loc : I ↪ Coordinate (l*m))
    {p : RatioLabel (Coordinate (l*m)) I → ℝ}
    {U : (Fin n → ℝ) → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ}
    {j : (Fin n → ℝ) → Coordinate (l*m) → ℝ}
open RatioDerivatives (Small)
open KernelJets (count monomial Selection Variation Motion)
variable {H r : ℕ} {t₀ : ℝ}
    [Fintype I] [DecidableEq I] {Γ : Type} [Fintype Γ]
    (lab : Γ ↪ RatioLabel (Coordinate (l*m)) I)
    {x : RatioLabel (Coordinate (l*m)) I → ℝ}
variable {c₁ : Selection Γ I N (0:Fin n → ℝ)}
    {A : (Fin n → ℝ) → Matrix I I ℝ}
    {J : Type} [Fintype J] [DecidableEq J]
    {b : (Fin n → ℝ) → J → Fin 3 → ℝ} {S : Set (I → ℝ)}
    (links : J ↪ Link (l*m)) (order : J × Fin 3 ≃ I) (s : Finset J)
    {E₀ L C : ℝ}
open MovingRatios (Joint Germ product weight totalRate)
open MovingWindows (restricted)
open Guarded (large embed)
open GroupedPaths (integralPrice)
open MeasureTheory
open scoped ENNReal
open MovingIntegral (density value jet Estimate Limit Input decision access)
open MovingWindows (blocks base position quotient copies Supply)
open HeldChart (observed active relative argument haar moving)
open MagneticGrid (originalJoinedDensity944)
variable {Out : Type} [Fintype Out] {F : Out → Config m → (I → ℝ) → ℂ}
    (hg : 0 < g) (hb : 0 < (β*(g:ℂ)^2).re)
    (hp : (restricted Y O loc V).PosDef) (hs : MeasurableSet S)
    (dom : HeldChart.domain order s V (blocks Y a O loc order) g S)
    (sup : Supply links loc order s N t g W D L C B M T E₀ V h β Y a O S)
variable {D₂ D₁ B₁ : ℝ}
    (joint : Joint loc lab links order s N V h g β Y a O S x K D₂)
    (le : n ≤ N) (old : Finset J)
    {P₁ : Out → S → ℝ}
    (d₁ : 0 ≤ D₁) (b₁ : 0 ≤ B₁)
    (smooth : ∀ i, Germ N V h D₁ (P₁ i) (read loc links order s g V Y a O (F i)))
    (hit : ∀ y, ∑ i, P₁ i y ≤ B₁)
variable (ex : Exclusion loc links order s old g V h Y a O S R F)

omit [Fintype J] in
include hs joint le d₁ b₁ smooth hit ex in
theorem localized :
    Estimate (restricted Y O loc V)⁻¹ (β*(g:ℂ)^2) V h
      (fun i => pull loc lab links order s g V β Y a O (F i) (S:=S))
      (Limit lab order old (β*(g:ℂ)^2) K R x n (D₁+D₂) B₁) := by
  have data := joint.2 R ∅ (by simp)
  obtain ⟨Z,v,r⟩ := joint.1
  refine localize (W:=fun i y => P₁ i y * weight lab x y) data hs b₁ le ?_ ?_
    order.toEmbedding old (survives loc lab links order s old ex) (add_nonneg d₁ v.rate)
  · intro y
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hit y) (v.pos y)
  intro i
  obtain ⟨U,u,b⟩ := smooth i
  refine ⟨_,u.mul v,?_⟩
  filter_upwards [b,r] with w bw rw' y
  rw [bw,rw',pull]

include hs dom sup joint le d₁ b₁ smooth hit ex in
theorem signed :
    let p := Limit lab order old (β*(g:ℂ)^2) K R x n (D₁+D₂) B₁
    Sheet loc lab links order s g V h β Y a O S F p ∧
    (S = HeldChart.cylinder order s V (blocks Y a O loc order) g →
      Inner loc order s g V h Y a O F →
      Full loc lab links order s g V h β Y a O S F p) := by
  have est := localized loc lab links order s hs joint le old d₁ b₁ smooth hit ex
  have z := sheet loc lab links order s hs dom sup est
  exact ⟨z,full loc lab links order s dom sup z⟩

end
end XuGap.ObservedIntegral
#print axioms XuGap.ObservedIntegral.localized
#print axioms XuGap.ObservedIntegral.signed
