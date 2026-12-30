import WilsonPatch.RemovalLaw

/-!
# Uniform excision preserves every joint finite limit along an arbitrary filter
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 (Config Site Link linkMeasure)
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
variable {S : MagneticScales}
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {b : Micro S} {n M : ℕ} [NeZero n] {p : PatchChoice} {K D B β r t : ℝ}
open Real (exp log)



open XuGap.MagneticMixedDerivatives947 (MagCoord)
open XuGap.MagneticFock947
variable {f g : MagCoord → ℝ} {s : Set (Config b.side)}

theorem same_limit {ι : Type*} {l : Filter ι}
    (S : ι → MagneticScales) (a : ∀ i, Micro (S i)) (p : PatchChoice)
    (u v : ι → MagCoord → ℝ) (s : ∀ i, Set (Config (a i).side))
    (t : Tendsto (fun i => (a i).side) l atTop)
    (r : ∀ᶠ i in l, stable p (a i) (s i) ∧ unitTest (testAt (a i).side (u i)) ∧
      unitTest (testAt (a i).side (v i))) (z : ℂ × ℂ) :
    Tendsto (fun i => originalValues p (a i) (u i) (v i)) l (𝓝 z) ↔
    Tendsto (fun i => outsideValues p (a i) (u i) (v i) (s i)) l (𝓝 z) := by
  apply error_iff (exponential_error t)
  filter_upwards [r] with i h
  exact ⟨by positivity,h.1.2.2.2.2 _ _ h.2.1 h.2.2⟩

theorem bounded_removal (p : PatchChoice) (B D : ℝ) :
    ∃ L : ℕ, ∀ i l : ℕ, L ≤ l →
    ∀ {S : MagneticScales} (b : Micro S), b.side = 32*3^i*3^l → b.β ≤ B*(b.side:ℝ)^2 →
    ∀ s : Set (Config b.side), MeasurableSet s → (∀ A ∈ s, action A ≤ D) → stable p b s := by
  obtain ⟨K,J,v⟩ := low_removal p B
  obtain ⟨N,h⟩ := eventually_atTop.1 ((threshold_diverges K).eventually (eventually_ge_atTop D))
  obtain ⟨k,r⟩ := pow_unbounded_of_one_lt N (by decide : 1<(3:ℕ))
  refine ⟨max J k,?_⟩
  intro i l a S b e q s m g
  have t : 3^k ≤ (3:ℕ)^l := Nat.pow_le_pow_right (by decide) (by omega)
  have y : N ≤ b.side := by
    rw [e]
    exact r.le.trans (t.trans (Nat.le_mul_of_pos_left _ (by positivity)))
  exact v i l (by omega) b e q s m fun A c => (g A c).trans (h _ y)

theorem smooth_removal (p : PatchChoice) (B D : ℝ) :
    ∃ L : ℕ, ∀ i l : ℕ, L ≤ l →
    ∀ {S : MagneticScales} (b : Micro S), b.side = 32*3^i*3^l → b.β ≤ B*(b.side:ℝ)^2 →
    ∀ s : Set (Config b.side), MeasurableSet s → (∀ A ∈ s, controlled D A) → stable p b s := by
  obtain ⟨L,v⟩ := bounded_removal p B (8*D^2)
  refine ⟨L,?_⟩
  intro i l a S b e q s m h
  exact v i l a b e q s m fun A c => bounded_energy (h A c)

#print axioms XuGap.MagneticGrid.WilsonPatch.same_limit
#print axioms XuGap.MagneticGrid.WilsonPatch.bounded_removal
#print axioms XuGap.MagneticGrid.WilsonPatch.smooth_removal

end XuGap.MagneticGrid.WilsonPatch
