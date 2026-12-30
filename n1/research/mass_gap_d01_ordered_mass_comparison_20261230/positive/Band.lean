import PositiveMass.Programme

/-! Each interval works for all smaller masses, including a common strictly positive choice. -/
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
variable {X : Notes tr} {F H : ℕ → ℕ → Word → ℂ}
variable {tr' : Trajectory} {S : Renormalization tr'} {W : Schwinger} {v : Vacua}
variable {cap : ℕ → ℝ} {A : ℕ → ℝ → Prop}

def admissible (tr : Trajectory) (m : ℕ → ℕ → ℝ) : Prop :=
  ∀ i j : ℕ, Tendsto (fun N => m i N / tr.a N * tr.β i N ^ j) atTop (𝓝 0)

def retune (D : Notes tr) (m : ℕ → ℕ → ℝ) (h₀ : ∀ i N, 0 ≤ m i N)
    (hl : admissible tr m) : Notes (replaceMass tr m h₀ hl) :=
  ⟨D.R,D.z,D.G,D.θ,D.a₀⟩

def controls (D X : Notes tr) : Prop :=
  passes D X ∧ passes D.mean (withMeans X)

theorem band (hD : LocalScalar D.z) (hX : LocalScalar X.z) (hc : ∀ N, 0 < cap N)
    (h : ∀ N, ∀ᶠ m in 𝓝 (0:ℝ), A N m) :
    ∃ r : ℕ → ℝ, (∀ N, 0 < r N ∧ r N < cap N) ∧
      ∀ m : ℕ → ℕ → ℝ, ∀ h₀ : ∀ i N, 0 ≤ m i N, (∀ i N, m i N ≤ r N) →
        ∃ hl : admissible tr m, (∀ i N, A N (m i N)) ∧
          controls (retune D m h₀ hl) (retune X m h₀ hl) := by
  obtain ⟨r,hr,hp⟩ := interval hD hX hc h
  refine ⟨r,hr,fun m h₀ hm => ?_⟩
  obtain ⟨hj,hl⟩ := hp m h₀ hm
  exact ⟨hl,fun i N => (hj i N).2.2,fun i N => (hj i N).1,fun i N => (hj i N).2.1⟩

def common (tr : Trajectory) (cap : ℕ → ℝ) : Prop :=
  ∃ r : ℕ → ℝ, (∀ N, 0 < r N ∧ r N < cap N) ∧ ∀ i N, tr.m i N = r N

theorem positive (hD : LocalScalar D.z) (hX : LocalScalar X.z) (hc : ∀ N, 0 < cap N) :
    ∃ (s : Trajectory) (D' X' : Notes s),
      massless s = massless tr ∧ common s cap ∧
      D'.R.ren = D.R.ren ∧ D'.z = D.z ∧ D'.G = D.G ∧ D'.θ = D.θ ∧ D'.a₀ = D.a₀ ∧
      X'.R.ren = X.R.ren ∧ X'.z = X.z ∧ X'.G = X.G ∧ X'.θ = X.θ ∧ X'.a₀ = X.a₀ ∧
      controls D' X' := by
  obtain ⟨r,hr,hp⟩ := band hD hX hc (A := fun _ _ => True)
    (fun _ => Eventually.of_forall fun _ => trivial)
  have h₀ : ∀ _ : ℕ, ∀ N, 0 ≤ r N := fun _ N => (hr N).1.le
  obtain ⟨hl,_,h⟩ := hp (fun _ N => r N) h₀ (fun _ _ => le_rfl)
  exact ⟨replaceMass tr (fun _ N => r N) h₀ hl,retune D _ h₀ hl,retune X _ h₀ hl,
    rfl,⟨r,hr,fun _ _ => rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,h⟩

#print axioms PositiveMass.admissible
#print axioms PositiveMass.retune
#print axioms PositiveMass.controls
#print axioms PositiveMass.band
#print axioms PositiveMass.common
#print axioms PositiveMass.positive

end PositiveMass
end
