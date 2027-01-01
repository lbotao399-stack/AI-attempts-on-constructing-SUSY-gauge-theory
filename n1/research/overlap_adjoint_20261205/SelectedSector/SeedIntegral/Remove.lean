import SeedIntegral.Equal

/-! Simultaneous transfer to the mixed integral with row-specific omitted cutoffs. The exponents and all event sets are unchanged. -/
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
open ProtectedIntegral (Plan Coefficient)
open Guarded (Record)
variable {d : ℕ} {Query Seed : Type} (p : Plan s (Fin d)) (blocked : Seed → Finset Query)
    (rows : Fin d → Record Query J) {cap : Fin d → ℝ} {coeff : Out → Coefficient p}
variable (old : Finset J) (A₀ : Config m → (I → ℝ) → ℂ)
    (hr : 0 < R)
variable (drop : Fin d → Finset J)
    (plateau : ∀ᶠ w in 𝓝 (0:Fin n → ℝ), let Z := ordered (slots h) V 1 w
      ∀ y, A₀ Z y ≠ 0 → ∀ i, ∀ j ∈ p.uses i, j ∈ drop i →
        ProtectedIntegral.cutoff (p.width i) t (basepoint order Z (blocks Y a O loc order) g y j) = 1)
variable {D' : ℝ}

omit [Fintype J] in
include hr plateau in
theorem remove (v : Combined loc lab links order s rows old
      (raw loc links order s p A₀ g t Y a O coeff)
      (branch loc links order s p blocked rows A₀ g t R Y a O coeff) V h g R β Y a O S x K D D' B₁) :
    Combined loc lab links order s rows old
      (mixed loc links order s p A₀ drop g t Y a O coeff)
      (mixedBranch loc links order s p blocked rows A₀ drop g t R Y a O coeff)
      V h g R β Y a O S x K D D' B₁ := by
  have e := unchanged loc links order s p A₀ drop plateau coeff
  have q := unchanged_branch loc links order s p blocked rows A₀ drop plateau coeff R
  refine combine loc lab links order s rows old _ _
    (transport loc lab links order s e v.1) ?_ ?_
  · intro added
    refine transport loc lab links order s ?_ (v.2.1 added)
    filter_upwards [q] with w hw
    exact fun k => hw k.1.val k.2
  · filter_upwards [e,q] with w ew qw
    intro Z i y
    rw [ew i y]
    refine Eq.trans ?_ (Finset.sum_congr rfl (fun k _ => (qw k i y).symm))
    simp only [raw,branch,join,← Finset.mul_sum,
      RareIntegral.pointwise loc links order s p blocked rows hr]

end
end XuGap.SeedIntegral
#print axioms XuGap.SeedIntegral.remove
