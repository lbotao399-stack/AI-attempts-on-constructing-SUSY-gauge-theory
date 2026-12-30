import PairObserver.Product
import PairObserver.Room

/-! One history, with the same observer and reading for every positive occupied minor, every rate and every degree. -/
noncomputable section
namespace PairObserver
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix
open scoped Matrix.L2OpNorm InnerProductSpace
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GWAlgebra
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
variable {n : ℕ} [NeZero n] {β m : ℝ} {U : Config n}
open XuGap.PositiveHistory XuGap.OriginalMeasure
variable (ha : gaugeDensity β U ≠ 0) (hm : 0 < m)
variable {L : Type} [DecidableEq L] {p : Finset L → ℝ} {R : ℝ}
  (C : Catalog (centered U m) p m R)
open XuGap.Sprint07 XuGap.Sprint07.Actual XuGap.MovingObserver
variable {k : ℕ} {B : Fine n →ₗ[ℂ] Fine k}
variable {h ε t q : ℝ}
open Finset
variable {F : Fine n →ₗ[ℂ] Fine n} {A S : ℝ}
open Module

structure Support (U : Config n) (m h ε : ℝ)
    (B : Fine n →ₗ[ℂ] Fine k) (F : Fine n →ₗ[ℂ] Fine n)
    (C : Catalog (centered U m) p m R) (I : Finset L) : Prop where
  observe : ∀ t q, C.price I ≤ t → ∀ x, kineticLow C I q x →
    sees B (yieldFactor h ε t (m^2+q)) (h^2) x
  hidden : ∀ t, C.price I ≤ t → ∀ x z, normalized B x = 0 →
    compressed (overlap U) (C.U I) x z →
    ((1-ε)*h^2 - t^2*m^2)*‖x‖^2 ≤ t^2*‖z‖^2
  count : (∀ x, B x = 0 → act (C.U I) x = 0) →
    ∀ t q, C.price I ≤ t → t^2*(m^2+q) < (1-ε)*h^2 →
      ∀ S : Submodule ℂ (Fine n), (∀ v ∈ S, kineticLow C I q v) →
        finrank ℂ S + 2*I.card ≤ finrank ℂ (LinearMap.range B)
  pairs : ∀ (v w : Slot n → ℂ),
    changeCost U (C.cell I) v w (read F v) (read F w) ≤
      6*(2/h)*(rowSize v * rowSize w)*C.price I
  words : ∀ {ι τ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq τ],
    ∀ (v w : ι → Slot n → ℂ) (S : ℝ), 0 ≤ S → (∀ i, rowSize (v i)*rowSize (w i) ≤ S) →
    ∀ (t : Finset τ) (cell : (ι → Bands U × Bands U) → τ)
      (u : (ι → Bands U × Bands U) → ℂ),
      (∀ f, cell f ∈ t) → ∀ W, 0 ≤ W → (∀ f, ‖u f‖ ≤ W) →
      readError U (C.cell I) F v w t cell u ≤
        wordCost m (2/h) S W (C.price I) I (Fintype.card ι)

include ha in
theorem Catalog.support (he : 0 ≤ ε) (hh : 0 < h)
    (hl : ∀ x, low U (h^2) x = x → (1-ε)*‖x‖^2 ≤ ‖normalized B x‖^2)
    (hg : ∀ v, normalized B v = 0 → (1-ε)*h^2 * ‖v‖^2 ≤ ‖dirac U v‖^2)
    (hf : Readable U B m (2/h) F)
    (I : Finset L) (hi : 0 < p I) :
    Support U m h ε B F C I := by
  refine ⟨fun _ _ hc => C.sees_compressed ha he hh.le hl I hi hc,
    fun _ hc _ _ => C.hidden_compressed ha hg I hi hc,
    fun hb _ _ hc => C.kinetic_plane ha hg I hi hc hb,?_,?_⟩
  · intro v w
    rw [← diff_sum]
    exact C.read_line ha hf (by positivity) I hi v w le_rfl
  intro ι τ _ _ _ v w S hS hs t cell u hc W hW hw
  exact C.read_word ha hf (by positivity) I hi v w hS hs t cell u hc hW hw

#print axioms PairObserver.Support
#print axioms PairObserver.Catalog.support

end PairObserver
end
