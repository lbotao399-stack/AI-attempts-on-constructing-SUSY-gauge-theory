import Regularity.LogRadius
import Regularity.Separate

/-!
# Separated profiles shrink along every inverse power of the original block radius
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory

open XuGap.NativePTransitions947 (Vec)
open XuGap.ActualStationaryHistoryProvider948
open XuGap.ActualStationaryHistoryNativeBand948
open XuGap.MagneticFock947
variable {S : MagneticScales} {p : PatchChoice} {a b : Vec}
variable {δ c C P : ℝ} {N : ℕ} {Λ Hist : Type*} {r : OriginalHistory Hist}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (t : Micro S) : NeZero t.side := ⟨(micro_side t).ne'⟩


def distinctTests (a b : Vec) (δ : ℝ) : Prop :=
  δ < 1/2 ∧ ContDiff ℝ ∞ (cap a δ) ∧ ContDiff ℝ ∞ (cap b δ) ∧
    isPeriodic (cap a δ) ∧ isPeriodic (cap b δ) ∧
    (∀ x, 0 ≤ cap a δ x) ∧ (∀ x, 0 ≤ cap b δ x) ∧
    cap a δ a = 1 ∧ cap b δ b = 1 ∧
    tsupport (cap a δ) ×ˢ tsupport (cap b δ) ⊆ offPeriods

theorem separated_onset (h : (a,b) ∈ offPeriods) {k : ℕ} (d : 0 < k) :
    ∀ᶠ x : ℝ in atTop, distinctTests a b (shrinking x k) := by
  obtain ⟨r,t,g⟩ := short_caps h
  exact ((shrinking_limit d).eventually (gt_mem_nhds t)).mono
    fun x q => g _ (shrinking_pos x k) q

theorem separated_response (q : 0 < c) (h : capBound c N)
    (p : PatchChoice) (r : OriginalHistory Hist) (Λ : Type*) (l : 0 ≤ C)
    (D w T : ℝ) (ha : a ∈ box) (hb : b ∈ box) (z : (a,b) ∈ offPeriods) :
    ∃ P : ℝ, 0 < P ∧ ∃ M₀ J : ℕ, 0 < M₀ ∧
    ∀ k : ℕ, 0 < k → ∀ᶠ x : ℝ in atTop,
      let δ := shrinking x k
      let M := inverseRadius P δ M₀ N
      distinctTests a b δ ∧ M₀ ≤ M ∧ P < (M:ℝ)*δ^N ∧ (M:ℝ)*δ^N ≤ P + M₀ + 2 ∧
      ∀ (S : MagneticScales), S.x = x → ∀ (Y : Boxes S),
        ((32*3^Y.i:ℕ):ℝ) ≤ T*blockRadius x →
        ∀ i j : ℕ, J ≤ j → joint p r Λ C D w c N M Y i j a b δ := by
  obtain ⟨P,v,M₀,H,J,m,f⟩ := shared_clock q h p r Λ l D w
  refine ⟨P,v,M₀,J,m,?_⟩
  intro k d
  filter_upwards [period_delay T H,separated_onset z d,sufficient_side P k N] with x y e u
  obtain ⟨m₀,m₁,m₂⟩ := width_bounds N M₀ v (shrinking_pos x k) (by linarith only [e.1])
  refine ⟨e,m₀,m₁,m₂,?_⟩
  intro S a₀ Y t i j b₀
  have s := (y Y.i t).le
  rw [←a₀] at s
  exact (f S Y i j s b₀ _ (shrinking_pos x k) e.1 (u S a₀ Y) a ha b hb).2.2.2

#print axioms XuGap.MagneticGrid.Regularity.distinctTests
#print axioms XuGap.MagneticGrid.Regularity.separated_onset
#print axioms XuGap.MagneticGrid.Regularity.separated_response

end XuGap.MagneticGrid.Regularity
