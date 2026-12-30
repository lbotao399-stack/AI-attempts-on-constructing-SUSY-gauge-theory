import PairedWords.SupportFamily
import PairedWords.NearPair

/-! Use the inverse translation inside a moving multilinear form. Only shifted strict pairs need pointwise bounds. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.ChargeWitness
variable {tr : Trajectory} {k : ℕ}
variable {D : Notes tr} {i : ℕ} {μ : Fin 4} {δ : ℝ} {p q u v w : Word} {A : Set Label}

variable {V : Fin k → Label} {f : Fin k → Test} {v : ℕ → E4}

theorem back_at (h : Conventions D) (hz : ScalarContinuous D i A)
    (b : MovingBound D i δ (wordAt V f) v) (hv : ∀ j, V j ∈ A)
    (hd : 0 < δ) (hw : Inside tr i δ (wordAt V f)) (t : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun N => wordO D.R D.z i N (wordAt V f) -
      wordO D.R D.z i N (shiftList (v N) (wordAt V f))) atTop (𝓝 0) := by
  have hc (j : Fin k) : HasCompactSupport (f j) := compact_support hw (mem_at V f j)
  have hS (j : Fin k) (g : Test) : g ∈ supportSpace f δ j ↔ tsupport g ⊆ region (f j) (δ/4) :=
    supp_iff (region_compact (hc j) _).isClosed _
  have tn : Tendsto (fun N => -v N) atTop (𝓝 0) := by simpa using t.neg
  have hlim := perturb (moving_control h hz b hv hw)
    (fun N j => shiftT (-v N) (f j)) f (fun j => (hS j _).mpr (base_mem _ (by positivity)))
    ((tn.eventually (Metric.closedBall_mem_nhds _ (show 0 < δ / 4 by positivity))).mono
      (fun N hN j => (hS j _).mpr (move_mem (by simpa [Metric.mem_closedBall] using hN) _)))
    (fun j => (translate_limit (hc j)).comp tn)
  simp only [moving_at_back] at hlim
  simpa only [moving_at] using hlim

theorem back_list (h : Conventions D) (hz : ScalarContinuous D i A)
    (b : MovingBound D i δ w v) (hv : ∀ r ∈ w, r.1 ∈ A) (hd : 0 < δ)
    (hw : Inside tr i δ w) (t : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun N => wordO D.R D.z i N w -
      wordO D.R D.z i N (shiftList (v N) w)) atTop (𝓝 0) := by
  have hh := back_at (V := fun j => (w.get j).1) (f := fun j => (w.get j).2)
    h hz (by rwa [as_word]) (fun j => hv _ (List.get_mem _ _)) hd (by rwa [as_word]) t
  rwa [as_word] at hh

def PairBound (D : Notes tr) (i : ℕ) (μ : Fin 4) (v : ℕ → E4) : Prop :=
  ∀ (δ : ℝ), 0 < δ → ∀ p q, Strict tr i μ δ D.G p → Strict tr i μ δ D.G q →
    ∃ C : ℝ, ∀ᶠ N in atTop,
      ‖wordO D.R D.z i N (shiftList (v N) (doubled D μ p q))‖ ≤ C

theorem return_pair (h : Conventions D) (hz : ScalarContinuous D i D.G)
    (b : PairBound D i μ v) (hd : 0 < δ)
    (hp : Strict tr i μ δ D.G p) (hq : Strict tr i μ δ D.G q) (t : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun N => wordO D.R D.z i N (doubled D μ p q) -
      wordO D.R D.z i N (shiftList (v N) (doubled D μ p q))) atTop (𝓝 0) := by
  refine back_list h hz ?_ (doubled_labels hp hq (theta_closed h)) hd (doubled_inside hp hq) t
  intro w hw
  obtain ⟨p',q',hp',hq',rfl⟩ := near_pair h hp hq hw
  exact b (δ/2) (by positivity) p' q' hp' hq'

#print axioms PairedWords.back_at
#print axioms PairedWords.back_list
#print axioms PairedWords.PairBound
#print axioms PairedWords.return_pair

end PairedWords
end
