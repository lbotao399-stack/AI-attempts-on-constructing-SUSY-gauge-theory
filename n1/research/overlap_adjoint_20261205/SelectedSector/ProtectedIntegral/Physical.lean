import ProtectedIntegral.Vary

/-! Assemble the physical test at the current mean plus g times the current array. At fixed hard inputs its exact pullback uses the translated old displacements. -/
namespace XuGap.ProtectedIntegral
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
open ObservedIntegral (read test Inner Sheet Full Exclusion)
open MovingWindows (velocity span)
open HeldChart (basepoint cylinder)
open scoped Matrix.Norms.Operator
variable {d E₁ R₁ B₁ D₁ D₂ : ℝ}
variable {Λ : Type} [Fintype Λ] (p : Plan s Λ)
    {cap fee : Λ → ℝ} {coeff : Out → Coefficient p}
variable (ht : 0 < t) (lt : t ≤ 1) (hw : 0 ≤ W) (hl : 0 ≤ L) (le : n ≤ N)
    (scale : t₀ ≤ t*W) (hz : ∀ i e, ‖h i e‖ ≤ t₀*tau P o e.1)
    (same : ∀ i k, loc (order (i,k)) = (links i,k)) (bound : ∀ i, tau P o (project (loc i)) ≤ L)
    (control : HeldChart.Control N E₀)
    (hC : ∀ i, Uniform N (p.width i) (fee i)) (hB : ∀ i, 0 ≤ cap i)
    (hg : 0 < g) (sup : Supply links loc order s N t g W D L C B M T E₀ V h β Y a O S)

def insertion (g t : ℝ) (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) (O : NativeWindowRoster (Coordinate (l*m)))
    (b : Coefficient p) (Z : Config m) (y : I → ℝ) :=
  assemble p t b (access loc links order s g Y a O Z y)
    (basepoint order Z (blocks Y a O loc order) g y)

omit [Fintype J] [DecidableEq J] [DecidableEq I] [Fintype Out] in
include ht in
theorem inner (small : ∀ i, 2*p.width i*t ≤ HeldChart.radius) :
    Inner loc order s g V h Y a O
      (fun k => insertion loc links order s p g t Y a O (coeff k)) := by
  filter_upwards with w
  intro Z k y e j hj
  obtain ⟨i,_,hi⟩ := supported p ht e j hj
  exact hi.trans (small i)

def center (g : ℝ) (V : Config m) (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) (O : NativeWindowRoster (Coordinate (l*m))) (y : S) :=
  access loc links order s g Y a O V y.val

def back (g : ℝ) (V : Config m) (h : Fin n → Link m → Fin 3 → ℝ)
    (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) (O : NativeWindowRoster (Coordinate (l*m)))
    (y : S) (w : Fin n → ℝ) (j : J) :=
  displacement loc links order g V h Y a O j y w

omit [Fintype J] in
include hg sup in
theorem returned (t : ℝ) :
    ∀ᶠ w in 𝓝 (0:Fin n → ℝ), ∀ (b : Coefficient p) (y : S),
      assemble p t b (center loc links order s g V Y a O y) (back loc links order g V h Y a O y w) =
      read loc links order s g V Y a O (insertion loc links order s p g t Y a O b) y
        (ordered (slots h) V 1 w) := by
  filter_upwards [sup.1] with w ew b y
  have eq := ew y
  rw [ObservedIntegral.read,insertion,center,access]
  dsimp only at eq
  rw [eq]
  unfold assemble
  apply Finset.prod_congr rfl
  intro i _
  apply congrArg (apply _ _)
  apply Finset.prod_congr rfl
  intro j hj
  exact congrArg (cutoff _ _) (exact_offset loc links order s hg j (p.sub i hj) y w).symm

end
end XuGap.ProtectedIntegral
#print axioms XuGap.ProtectedIntegral.insertion
#print axioms XuGap.ProtectedIntegral.inner
#print axioms XuGap.ProtectedIntegral.center
#print axioms XuGap.ProtectedIntegral.back
#print axioms XuGap.ProtectedIntegral.returned
