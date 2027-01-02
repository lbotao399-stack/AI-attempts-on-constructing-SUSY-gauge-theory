import MovingRatios.Rate

/-! All physical exponents use the same moving arguments and retain every ordered residual step. The equality is simultaneous across the protected chart. -/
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

open MovingWindows (position quotient adjust copies)
open KernelJets (ratios)

def product (g : ℝ) (V : Config m) (β : ℂ)
    (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) (O : NativeWindowRoster (Coordinate (l*m)))
    (y : S) (Z : Config m) :=
  quotient g V links loc order s β Y a O y Z *
    ∏ i, selectedRatioMayer (Y Z) O (a Z) β g loc lab i
      (position g V links loc order s Y a O y Z)

def Germ (N : ℕ) (V : Config m) (h : Fin n → Link m → Fin 3 → ℝ)
    (D : ℝ) (P : S → ℝ) (f : S → Config m → ℂ) : Prop :=
  ∃ F, Variation N 0 D P F ∧
    ∀ᶠ w in 𝓝 (0:Fin n → ℝ), ∀ y, F y w = f y (ordered (slots h) V 1 w)

def weight (x : RatioLabel (Coordinate (l*m)) I → ℝ) (y : S) :=
  ∏ i, GroupedPaths.ratioPrice (count ∘ (pair ∘ lab)) (x ∘ lab) i y.val

omit [Fintype J] in
include z e motion in
theorem germ (hn : 1 ≤ N) (bound : ∀ i, tau P o (project (loc i)) ≤ L) :
    Germ N V h (totalRate N (Fintype.card I) (Fintype.card Γ) s.card t g W D L C B M T E₀ β)
      (weight lab x (S:=S)) (product loc lab links order s g V β Y a O) := by
  refine ⟨_,factors loc lab z links order s motion hn bound,?_⟩
  filter_upwards [MovingWindows.matchRatio links loc order s (g:=g) (β:=β) (S:=S) e,
    MovingWindows.coordinates links loc order s (S:=S) (g:=g) h e,z.2.2.2] with w eq pos coef y
  rw [product,eq,ratios,(pos y).1]
  refine congrArg (fun x : ℂ => quotient g V links loc order s β Y a O y (ordered (slots h) V 1 w)*x) ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [z.1,Function.comp_apply,read,selectedRatioMayer,ratioExponent,coef]

end
end XuGap.MovingRatios
#print axioms XuGap.MovingRatios.product
#print axioms XuGap.MovingRatios.Germ
#print axioms XuGap.MovingRatios.weight
#print axioms XuGap.MovingRatios.germ
