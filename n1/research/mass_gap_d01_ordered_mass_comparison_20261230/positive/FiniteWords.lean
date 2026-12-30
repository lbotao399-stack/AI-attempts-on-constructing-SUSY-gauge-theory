import PositiveMass.Uniform
import LatticeDag.Ordered.MassZero

/-! The same cutoff comparison holds for every finite list and every finite tuple. -/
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

theorem finite_tests (w : Word) (r : ℕ) :
    ∃ M : ℝ, ∀ p ∈ w, ∀ j ≤ r, SchwartzMap.seminorm ℂ 0 j p.2 ≤ M := by
  classical
  let f := fun a : (↥w.toFinset × Fin (r+1)) => SchwartzMap.seminorm ℂ 0 a.2.val a.1.val.2
  obtain ⟨M,hM⟩ := (Set.finite_range f).bddAbove
  refine ⟨M,fun p hp j hj => hM ?_⟩
  exact ⟨(⟨p,List.mem_toFinset.mpr hp⟩,⟨j,Nat.lt_succ_of_le hj⟩),rfl⟩

theorem Uniform.word (h : Uniform F H) (w : Word) :
    ∀ᶠ N in atTop, ∀ i ≤ N, ‖F i N w - H i N w‖ ≤ tolerance N := by
  classical
  obtain ⟨r,h⟩ := h
  let A := w.toFinset.image Prod.fst
  obtain ⟨M,hM⟩ := finite_tests w (r A)
  filter_upwards [h A w.length M] with N h i hi
  exact h i hi w le_rfl (fun p hp => Finset.mem_image.mpr ⟨p,List.mem_toFinset.mpr hp,rfl⟩) hM

theorem Uniform.limit (h : Uniform F H) (w : Word) (i : ℕ) :
    Tendsto (fun N => F i N w - H i N w) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ tolerance_limit
  filter_upwards [h.word w,eventually_ge_atTop i] with N hn hi
  exact hn i hi

theorem Uniform.near (h : Uniform F H) (tr : Trajectory) : Near tr F H :=
  fun w _ => Eventually.of_forall (h.limit w)

variable {tr' : Trajectory} {S : Renormalization tr'}

def SameCorr (R : Renormalization tr) (S : Renormalization tr') : Prop :=
  ∀ i k (V : Fin k → Label) (f : Fin k → Test),
    Tendsto (fun N => R.corr i N V f - S.corr i N V f) atTop (𝓝 0)

theorem Uniform.corr (h : Uniform (Xi.corrA R) (Xi.corrA S)) : SameCorr R S := by
  intro i k V f
  simpa only [LatticeDag.Xi.corrA_ofFn] using h.limit (List.ofFn fun j => (V j,f j)) i

#print axioms PositiveMass.finite_tests
#print axioms PositiveMass.Uniform.word
#print axioms PositiveMass.Uniform.limit
#print axioms PositiveMass.Uniform.near
#print axioms PositiveMass.SameCorr
#print axioms PositiveMass.Uniform.corr

end PositiveMass
end
