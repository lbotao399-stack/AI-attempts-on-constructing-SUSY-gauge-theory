import PositiveMass.Insertions
import OrderedMass.UniformContact

/-! One-lattice errors in the original measures, including a margin to retie every scalar. -/
noncomputable section
namespace PositiveMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact LatticeDag.Ordered
variable {tr : Trajectory} {R : Renormalization tr} {D : Notes tr} {i N n B k : ℕ}
variable {z : ℕ → ℕ → Label → Test → ℂ} {w : Word} {η : ℝ}
open OrderedMass
variable {X : Notes tr}

def trial (tr : Trajectory) (i N : ℕ) (m : ℝ) :
    (Config (tr.size i N) → Obs (tr.size i N)) →ₗ[ℂ] ℂ :=
  value _ (tr.β i N) m

def rawReading (D : Notes tr) (i N : ℕ) (m : ℝ) (w : Word) : ℂ :=
  trial tr i N m (wordObs D.R D.z i N w)

def orderedReading (X : Notes tr) (i N : ℕ) (m : ℝ) (w : Word) : ℂ :=
  trial tr i N m (product X.R X.z i N w)

def stable (F : ℝ → Word → ℂ) (n B k : ℕ) (η m : ℝ) : Prop :=
  ∃ K t : ℝ, 0 ≤ K ∧ 0 < t ∧ t ≤ 1 ∧ price k (K+1) (t+t+t) + t ≤ η ∧
    ∀ w ∈ rows n B k, ‖F 0 w‖ ≤ K ∧ ‖F m w - F 0 w‖ ≤ t

theorem stable_near {F : Word → Config (tr.size i N) → Obs (tr.size i N)}
    (hF : Box (F '' rows n B k)) (hη : 0 < η) :
    ∀ᶠ m in 𝓝 (0:ℝ), stable (fun s w => trial tr i N s (F w)) n B k η m := by
  obtain ⟨K,hK,h₀⟩ := hF.upper (trial tr i N 0)
  obtain ⟨t,ht,h₁,h₂⟩ := choose_small k (K+1) hη
  filter_upwards [hF.uniform (trial tr i N) (value_continuous tr i N) ht] with m hm
  refine ⟨K,t,hK,ht,h₁,h₂,?_⟩
  intro w hw
  exact ⟨h₀ _ ⟨w,hw,rfl⟩,hm _ ⟨w,hw,rfl⟩⟩

def goodStep (D X : Notes tr) (i N n B k : ℕ) (η m : ℝ) : Prop :=
  stable (rawReading D i N) n B k η m ∧
  stable (orderedReading X i N) n B k η m

theorem good_near (hD : LocalScalar D.z) (hX : LocalScalar X.z) (i N n B k : ℕ)
    (hη : 0 < η) : ∀ᶠ m in 𝓝 (0:ℝ), goodStep D X i N n B k η m :=
  (stable_near (tr := tr) (i := i) (N := N) (plain_box D.R hD i N n B k) hη).and
    (stable_near (tr := tr) (i := i) (N := N) (ordered_box X.R hX i N n B k) hη)

#print axioms PositiveMass.trial
#print axioms PositiveMass.rawReading
#print axioms PositiveMass.orderedReading
#print axioms PositiveMass.stable
#print axioms PositiveMass.stable_near
#print axioms PositiveMass.goodStep
#print axioms PositiveMass.good_near

end PositiveMass
end
