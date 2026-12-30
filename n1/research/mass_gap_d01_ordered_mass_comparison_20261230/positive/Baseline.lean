import PositiveMass.Band

/-! Continuity works at every admissible baseline, even when only some of its masses vanish. -/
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
open Polynomial

def shifted (tr : Trajectory) (i N : ℕ) (u : ℝ) :
    (Config (tr.size i N) → Obs (tr.size i N)) →ₗ[ℂ] ℂ :=
  value _ (tr.β i N) (tr.m i N + u)

theorem shifted_continuous (tr : Trajectory) (i N : ℕ)
    (v : Config (tr.size i N) → Obs (tr.size i N)) :
    ContinuousAt (fun u => shifted tr i N u v) 0 := by
  simp only [shifted,value_apply]
  have h : Continuous (fun u : ℝ => ((tr.m i N + u : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.add continuous_id)
  refine ((Polynomial.continuous _).comp h).continuousAt.div
    ((Polynomial.continuous _).comp h).continuousAt ?_
  simp only [Function.comp_apply,add_zero,partition_real,mul_one]
  exact nonzero_vac tr i N

def baseline (R : Renormalization tr) (i N : ℕ) (u : ℝ) (w : Word) : ℂ :=
  shifted tr i N u (wordObs R (mean R) i N w)

theorem baseline_near (R : Renormalization tr) (i N n B k : ℕ) (hη : 0 < η) :
    ∀ᶠ u in 𝓝 (0:ℝ), stable (baseline R i N) n B k η u := by
  have hF := plain_box R (mean_scalar R) i N n B k
  obtain ⟨K,hK,h₀⟩ := hF.upper (shifted tr i N 0)
  obtain ⟨t,ht,h₁,h₂⟩ := choose_small k (K+1) hη
  filter_upwards [hF.uniform (shifted tr i N) (shifted_continuous tr i N) ht] with u hu
  refine ⟨K,t,hK,ht,h₁,h₂,?_⟩
  intro w hw
  exact ⟨h₀ _ ⟨w,hw,rfl⟩,hu _ ⟨w,hw,rfl⟩⟩

def incrementOK (R : Renormalization tr) (N : ℕ) (u : ℝ) : Prop :=
  ∀ i ≤ N, ∀ n ≤ N, ∀ B ≤ N, ∀ k ≤ N, stable (baseline R i N) n B k (tolerance N) u

theorem increments_near (R : Renormalization tr) (N : ℕ) :
    ∀ᶠ u in 𝓝 (0:ℝ), incrementOK R N u :=
  (Set.finite_Iic N).eventually_all.mpr fun i _ =>
  (Set.finite_Iic N).eventually_all.mpr fun n _ =>
  (Set.finite_Iic N).eventually_all.mpr fun B _ =>
  (Set.finite_Iic N).eventually_all.mpr fun k _ => baseline_near R i N n B k (tolerance_pos N)

#print axioms PositiveMass.shifted
#print axioms PositiveMass.shifted_continuous
#print axioms PositiveMass.baseline
#print axioms PositiveMass.baseline_near
#print axioms PositiveMass.incrementOK
#print axioms PositiveMass.increments_near

end PositiveMass
end
