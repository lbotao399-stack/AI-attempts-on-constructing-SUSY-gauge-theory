import SeedIntegral.Transport

/-! Only insert cutoffs on the specified links. Preserve every coefficient argument, ordered guard read, principal profile and companion event. -/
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
open MovingIntegral (access)
open MovingWindows (blocks)
variable {Out : Type} [Fintype Out] {F : Out → Config m → (I → ℝ) → ℂ}
open HeldChart (basepoint)
variable {B₁ D₂ : ℝ}
open ProtectedIntegral (Plan Coefficient sample shield)
open Guarded (Record remote picks)
variable {d : ℕ} {Query Seed : Type} (p : Plan s (Fin d)) (blocked : Seed → Finset Query)
    (rows : Fin d → Record Query J) {cap : Fin d → ℝ} {coeff : Out → Coefficient p}
variable (old : Finset J) (A₀ : Config m → (I → ℝ) → ℂ)
    (hr : 0 < R)
variable (drop : Fin d → Finset J)
    (plateau : ∀ᶠ w in 𝓝 (0:Fin n → ℝ), let Z := ordered (slots h) V 1 w
      ∀ y, A₀ Z y ≠ 0 → ∀ i, ∀ j ∈ p.uses i, j ∈ drop i →
        ProtectedIntegral.cutoff (p.width i) t (basepoint order Z (blocks Y a O loc order) g y j) = 1)

def remaining (t : ℝ) (i : Fin d) (v : J → Fin 3 → ℝ) :=
  ∏ j ∈ p.uses i \ drop i, ProtectedIntegral.cutoff (p.width i) t (v j)

def mixed (g t : ℝ)
    (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) (O : NativeWindowRoster (Coordinate (l*m)))
    (coeff : Out → Coefficient p) (k : Out) (Z : Config m) (y : I → ℝ) :=
  A₀ Z y * ∏ i, ProtectedIntegral.apply (p.kind i)
    (sample p (coeff k) i (access loc links order s g Y a O Z y))
    (remaining s p drop t i (basepoint order Z (blocks Y a O loc order) g y))

def mixedBranch (g t R : ℝ)
    (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) (O : NativeWindowRoster (Coordinate (l*m)))
    (coeff : Out → Coefficient p) (q : picks rows) (k : Out) (Z : Config m) (y : I → ℝ) :=
  A₀ Z y * ∏ i, RareIntegral.branch (p.kind i) (remote blocked (rows i)) R
    (sample p (coeff k) i (access loc links order s g Y a O Z y))
    (remaining s p drop t i (basepoint order Z (blocks Y a O loc order) g y))
    (RareIntegral.guard (rows i) (HeldChart.blocks order y)) (q i)

omit [Fintype J] [Fintype Out] [DecidableEq I] [NeZero l] [NeZero m] in
include plateau in
theorem keep :
    ∀ᶠ w in 𝓝 (0:Fin n → ℝ), let Z := ordered (slots h) V 1 w
      ∀ y, A₀ Z y ≠ 0 → ∀ i, let v := basepoint order Z (blocks Y a O loc order) g y
        remaining s p drop t i v = shield p t i v := by
  filter_upwards [plateau] with w ew
  intro Z y nz i v
  apply Finset.prod_subset Finset.sdiff_subset
  intro j hj no
  exact ew y nz i j hj (by by_contra h; exact no (Finset.mem_sdiff.mpr ⟨hj,h⟩))

end
end XuGap.SeedIntegral
#print axioms XuGap.SeedIntegral.remaining
#print axioms XuGap.SeedIntegral.mixed
#print axioms XuGap.SeedIntegral.mixedBranch
#print axioms XuGap.SeedIntegral.keep
