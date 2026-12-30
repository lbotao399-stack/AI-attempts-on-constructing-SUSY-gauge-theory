import PositiveMass.Increment

/-! Uniformity around an arbitrary baseline survives every positive increment in the interval. -/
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
variable {cap : ℕ → ℝ}
variable {e : Bump tr}

theorem bump_uniform (h : ∀ N, incrementOK R N (e.d N)) :
    Uniform (Xi.corrA (e.fields R)) (Xi.corrA R) := by
  choose r b hb using finite_labels
  refine ⟨r,?_⟩
  intro A k M
  obtain ⟨j,hj⟩ := exists_nat_gt M
  let B := max j (b A)
  have hB : M ≤ (B : ℝ) := hj.le.trans (Nat.cast_le.mpr (le_max_left _ _))
  filter_upwards [eventually_ge_atTop (r A),eventually_ge_atTop B,eventually_ge_atTop k]
    with N hr hn hk i hi w hw ha hf
  refine bump_row e (h N i hi _ hr _ hn _ hk) ⟨hw,?_⟩
  intro p hp
  exact ⟨hull_mono (hb A _ (ha p hp)) (le_max_right _ _),
    fun l hl => (hf p hp l hl).trans hB⟩

theorem radius_of_conditions (tr : Trajectory) {A : ℕ → ℝ → Prop}
    (hc : ∀ N, 0 < cap N) (h : ∀ N, ∀ᶠ u in 𝓝 (0:ℝ), A N u) :
    ∃ r : Bump tr, (∀ N, r.d N < cap N) ∧
      ∀ N u, 0 ≤ u → u ≤ r.d N → A N u := by
  choose r hr using closed_interval tr hc h
  have hr' : ∀ N, checks tr A N (r N) :=
    fun N => (hr N).2.2 _ (hr N).1.le le_rfl
  have hl : admissible tr (fun _ _N => r _N) :=
    decay (fun _ N => (hr N).1.le) (fun _ N => hr' N)
  exact ⟨⟨r,fun N => (hr N).1,hl⟩,fun N => (hr N).2.1,
    fun N u hu h' => ((hr N).2.2 u hu h').1⟩

theorem radius (R : Renormalization tr) (hc : ∀ N, 0 < cap N) :
    ∃ r : Bump tr, (∀ N, r.d N < cap N) ∧
      ∀ b : Bump tr, (∀ N, b.d N ≤ r.d N) →
        Uniform (Xi.corrA (b.fields R)) (Xi.corrA R) := by
  obtain ⟨e,he,ht⟩ := radius_of_conditions tr hc (increments_near R)
  exact ⟨e,he,fun b hb => bump_uniform fun N => ht N _ (b.positive N).le (hb N)⟩

#print axioms PositiveMass.bump_uniform
#print axioms PositiveMass.radius_of_conditions
#print axioms PositiveMass.radius

end PositiveMass
end
