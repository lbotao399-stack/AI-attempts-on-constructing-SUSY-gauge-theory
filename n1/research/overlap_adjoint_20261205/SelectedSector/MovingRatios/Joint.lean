import MovingRatios.Germ

/-! For any finite distinct selection, the smooth product, the endpoint reserve and every supported event are supplied by one selected marginal. -/
namespace XuGap.MovingRatios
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
open RatioDerivatives (Small Estimate)
open KernelJets (count monomial Selection Variation Motion)
variable {H r : ℕ} {t₀ : ℝ}
    [Fintype I] [DecidableEq I] {Γ : Type} [Fintype Γ]
    (lab : Γ ↪ RatioLabel (Coordinate (l*m)) I)
    {x : RatioLabel (Coordinate (l*m)) I → ℝ}
    (u : Ready N P o V h Y a O β g loc K x)
variable {c₁ : Selection Γ I N (0:Fin n → ℝ)}
    (z : Realizes loc lab N P o V h Y a O β g x c₁)
    {A : (Fin n → ℝ) → Matrix I I ℝ}
    {J : Type} [Fintype J] [DecidableEq J]
    {b : (Fin n → ℝ) → J → Fin 3 → ℝ} {S : Set (I → ℝ)}
    (links : J ↪ Link (l*m)) (order : J × Fin 3 ≃ I) (s : Finset J)
    {E₀ L C : ℝ}
    (e : MovingWindows.Agreement loc order (V:=V) (Y:=Y) (a:=a) (O:=O) h A b)
    (motion : MovingWindows.Moving links order s N t g W D L C B M T E₀ β A b S V h)

open MovingWindows (restricted Supply)
open Guarded (large)
variable {k : ℝ} (v : RatioWords.Marginal (Y V) O M k)
    {δ : ℝ} (hd : 0 < δ) (low : δ ≤ (β*(g:ℂ)^2).re)

def Joint (N : ℕ) (V : Config m) (h : Fin n → Link m → Fin 3 → ℝ) (g : ℝ) (β : ℂ)
    (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) (O : NativeWindowRoster (Coordinate (l*m)))
    (S : Set (I → ℝ)) (x : RatioLabel (Coordinate (l*m)) I → ℝ) (K R : ℝ) :=
  Germ N V h R (weight lab x (S:=S)) (product loc lab links order s g V β Y a O) ∧
  ∀ (b : ℝ) (old : Finset J), (∀ y ∈ S, ∀ i ∈ old, large order.toEmbedding b y i) →
    Data lab order (β*(g:ℂ)^2) K b (restricted Y O loc V) S old x
      (selectedRatioMayer (Y V) O (a V) β g loc lab)

omit [Fintype J] in
include v hd low in
theorem joint (rdy : Ready N P o V h Y a O β g loc (δ⁻¹*k) x)
    (p : Supply links loc order s N t g W D L C B M T E₀ V h β Y a O S)
    (hn : 1 ≤ N) (bound : ∀ i, tau P o (project (loc i)) ≤ L) :
    Joint loc lab links order s N V h g β Y a O S x (δ⁻¹*k)
      (totalRate N (Fintype.card I) (Fintype.card Γ) s.card t g W D L C B M T E₀ β) := by
  obtain ⟨A,b,e,_,_,_,m,_⟩ := p.2.2.2
  obtain ⟨c,z⟩ := realize loc lab rdy
  exact ⟨germ loc lab z links order s e m hn bound,fun _ old event =>
    data loc lab z order e v hd low rdy old event⟩

end
end XuGap.MovingRatios
#print axioms XuGap.MovingRatios.Joint
#print axioms XuGap.MovingRatios.joint
