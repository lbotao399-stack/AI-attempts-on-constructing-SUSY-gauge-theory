import PositiveMass.Homogeneous

/-! Transport both fixed-period bounds and the bound on all cutoff limits. -/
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

theorem Uniform.symm (h : Uniform F H) : Uniform H F := by
  obtain ⟨r,h⟩ := h
  refine ⟨r,fun A k M => ?_⟩
  filter_upwards [h A k M] with N ht i hi w hw ha hf
  rw [norm_sub_rev]
  exact ht i hi w hw ha hf

theorem enlarge {s : Finset (ℕ × ℕ)} {r : ℕ} {f : Fin k → Test} {a b : ℂ} {C t : ℝ}
    (h : ‖a - b‖ ≤ t * semi (norms r) f) (ht : t ≤ 1)
    (hb : ‖b‖ ≤ C * semi s f) :
    ‖a‖ ≤ (max C 0 + 1) * semi (s ∪ norms r) f := by
  have h₀ := semi_nonneg s f
  have h₁ := semi_nonneg (norms r) f
  have h₂ := semi_mono (s' := s ∪ norms r) Finset.subset_union_left f
  have h₃ := semi_mono (s' := s ∪ norms r) Finset.subset_union_right f
  have h₄ := mul_le_mul (le_max_left C 0) h₂ h₀ (le_max_right _ _)
  have h₅ := mul_le_mul_of_nonneg_right ht h₁
  rw [add_mul,one_mul]
  linarith [norm_sub_norm_le a b]

theorem Uniform.bounds (h : Uniform (Xi.corrA R) (Xi.corrA S))
    (hs : LatticeGap.Bounds S) : LatticeGap.Bounds R := by
  intro k V ρ ε he
  obtain ⟨C,s,hb⟩ := hs k V ρ ε he
  obtain ⟨r,hr⟩ := h.seminorm V
  refine ⟨max C 0 + 1,s ∪ norms r,?_⟩
  filter_upwards [hb] with i hb
  filter_upwards [hb,hr,eventually_ge_atTop i,tolerance_eventually zero_lt_one]
    with N hb hn hi ht f hf ht'
  exact enlarge (hn i hi f) ht (hb f hf ht')

theorem Uniform.period (h : Uniform (Xi.corrA R) (Xi.corrA S))
    (hs : FixedPeriodBound S) : FixedPeriodBound R := by
  intro k V ρ ε he
  obtain ⟨r,hr⟩ := h.seminorm V
  filter_upwards [hs k V ρ ε he] with i hb
  obtain ⟨C,s,hb⟩ := hb
  refine ⟨max C 0 + 1,s ∪ norms r,?_⟩
  filter_upwards [hb,hr,eventually_ge_atTop i,tolerance_eventually zero_lt_one]
    with N hb hn hi ht f hf
  exact enlarge (hn i hi f) ht (hb f hf)

theorem SameCorr.bound (hc : SameCorr R S) (hs : LimitBound S) : LimitBound R := by
  intro k V ρ ε he
  obtain ⟨C,s,h⟩ := hs k V ρ ε he
  refine ⟨C,s,?_⟩
  filter_upwards [h] with i hi
  intro c hm J hj
  apply hi c hm J
  intro f hf
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using
    ((hc.swap i k V f).comp hm.tendsto_atTop).add (hj f hf)

theorem bounds_iff (h : Uniform (Xi.corrA R) (Xi.corrA S)) :
    (LatticeGap.Bounds R ↔ LatticeGap.Bounds S) ∧
    (FixedPeriodBound R ↔ FixedPeriodBound S) ∧ (LimitBound R ↔ LimitBound S) :=
  ⟨⟨h.symm.bounds,h.bounds⟩,⟨h.symm.period,h.period⟩,⟨h.corr.swap.bound,h.corr.bound⟩⟩

#print axioms PositiveMass.Uniform.symm
#print axioms PositiveMass.enlarge
#print axioms PositiveMass.Uniform.bounds
#print axioms PositiveMass.Uniform.period
#print axioms PositiveMass.SameCorr.bound
#print axioms PositiveMass.bounds_iff

end PositiveMass
end
