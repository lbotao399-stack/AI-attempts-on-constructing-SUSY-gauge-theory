import PositiveMass.Intervals

/-! A common admissible interval at every cutoff, with any additional open condition. -/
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
variable {cap : ℕ → ℝ} {A : ℕ → ℝ → Prop} {X : Notes tr}

def allTests (D X : Notes tr) (N : ℕ) (m : ℝ) : Prop :=
  ∀ i ≤ N, ∀ n ≤ N, ∀ B ≤ N, ∀ k ≤ N, goodStep D X i N n B k (tolerance N) m

theorem all_near (hD : LocalScalar D.z) (hX : LocalScalar X.z) (N : ℕ) :
    ∀ᶠ m in 𝓝 (0:ℝ), allTests D X N m :=
  (Set.finite_Iic N).eventually_all.mpr fun i _ =>
  (Set.finite_Iic N).eventually_all.mpr fun n _ =>
  (Set.finite_Iic N).eventually_all.mpr fun B _ =>
  (Set.finite_Iic N).eventually_all.mpr fun k _ => good_near hD hX i N n B k (tolerance_pos N)

def withMeans (X : Notes tr) : Notes tr :=
  { X with z := LatticeDag.Ordered.meanO X.R }

def joint (D X : Notes tr) (A : ℕ → ℝ → Prop) (N : ℕ) (m : ℝ) : Prop :=
  allTests D X N m ∧ allTests D.mean (withMeans X) N m ∧ A N m

theorem joint_near (hD : LocalScalar D.z) (hX : LocalScalar X.z)
    (h : ∀ N, ∀ᶠ m in 𝓝 (0:ℝ), A N m) (N : ℕ) :
    ∀ᶠ m in 𝓝 (0:ℝ), joint D X A N m :=
  (all_near hD hX N).and ((all_near (D := D.mean) (X := withMeans X)
    (mean_scalar D.R) (ordered_mean_scalar X.R) N).and (h N))

def passes (D X : Notes tr) : Prop :=
  ∀ i N, allTests D X N (tr.m i N)

def replaceMass (tr : Trajectory) (m : ℕ → ℕ → ℝ) (h₀ : ∀ i N, 0 ≤ m i N)
    (hl : ∀ i j : ℕ, Tendsto (fun N => m i N / tr.a N * tr.β i N ^ j) atTop (𝓝 0)) :
    Trajectory := { tr with m := m, m_nonneg := h₀, m_lim := hl }

theorem interval (hD : LocalScalar D.z) (hX : LocalScalar X.z) (hc : ∀ N, 0 < cap N)
    (h : ∀ N, ∀ᶠ m in 𝓝 (0:ℝ), A N m) :
    ∃ r : ℕ → ℝ, (∀ N, 0 < r N ∧ r N < cap N) ∧
      ∀ m : ℕ → ℕ → ℝ, (∀ i N, 0 ≤ m i N) → (∀ i N, m i N ≤ r N) →
        (∀ i N, joint D X A N (m i N)) ∧
        ∀ i j : ℕ, Tendsto (fun N => m i N / tr.a N * tr.β i N ^ j) atTop (𝓝 0) := by
  choose r hr using closed_interval tr hc (joint_near hD hX h)
  refine ⟨r,fun N => ⟨(hr N).1,(hr N).2.1⟩,?_⟩
  intro m hm hmr
  have h' := fun i N => (hr N).2.2 (m i N) (hm i N) (hmr i N)
  exact ⟨fun i N => (h' i N).1,decay hm h'⟩

#print axioms PositiveMass.allTests
#print axioms PositiveMass.all_near
#print axioms PositiveMass.withMeans
#print axioms PositiveMass.joint
#print axioms PositiveMass.joint_near
#print axioms PositiveMass.passes
#print axioms PositiveMass.replaceMass
#print axioms PositiveMass.interval

end PositiveMass
end
