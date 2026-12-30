import ToVXMove
import ToVPMean
import FdTraceTests
import OddFaces

/-! Identification at a single time uses the ordinary finite-scale averages.
No interchange of a contact limit and the integral in time is needed. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open GoT GoT.Theory OsReflection FieldReconstruction
namespace GapWords
variable {T : Theory} {L : Type} {R : Alphabet L} {M : Motion R}
  {C : ℝ≥0 → Word R → Word R} {h : List L → ℂ} {D : Probes T L}
  {J : SpatialKernel T (Word R)} {V : T.L}

theorem at_time (s : ∀ t w, (C t w).val = translate M (time t) w.val)
    (z : ∀ x w, h (translate M x w) = h w) (c : ContactReads (wordProbes R h D) J)
    (a : L) (i u : Word R) (τ : ℝ≥0) (t : ℝ) (j : 0 < t) (k : t < (τ : ℝ))
    (g : SpaceTest) (d : ℝ → ℂ)
    (r : FiniteAverages M h D V a i (translate M (time τ) u.val) t g d) :
    J V g (C t.toNNReal i) (C ((τ : ℝ)-t).toNNReal u) = scalar R a i u * d t := by
  obtain ⟨K,p,m,l,e,y⟩ := r
  apply tendsto_nhds_unique (c V g _ _)
  refine ((OSInsertion.limit_avg m l e).const_mul (scalar R a i u)).congr' ?_
  filter_upwards [y] with n hn
  exact (congrArg (scalar R a i u * ·) hn.2.symm).trans
    (move_probe s z D V g a i u τ t j k n hn.1).symm

theorem identify (s : ∀ t w, (C t w).val = translate M (time t) w.val)
    (z : ∀ x w, h (translate M x w) = h w) (c : ContactReads (wordProbes R h D) J)
    (a : L) (i u : Word R) (τ : ℝ≥0) (f : Test) (hf : HasCompactSupport f)
    (d : ℝ → SpaceTest → ℂ)
    (r : ∀ t : ℝ, 0 < t → t < (τ : ℝ) → ∀ g : SpaceTest, HasCompactSupport g →
      FiniteAverages M h D V a i (translate M (time τ) u.val) t g (fun v => d v g))
    (w : ℂ) (t : ℝ) :
    layerEntry C J τ (w • V) f u i t =
      w * scalar R a i u * (if 0 < t ∧ t < (τ : ℝ) then d t (spatialSlice t f) else 0) := by
  unfold layerEntry
  split_ifs with k
  · have p : HasCompactSupport (spatialSlice t f) :=
      trace_compact (OddLocal.compact_tr _ hf _)
    rw [map_smul,LinearMap.smul_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,
      at_time s z c a i u τ t k.1 k.2 _ _ (r t k.1 k.2 _ p),mul_assoc]
  rw [mul_zero]

#print axioms GapWords.at_time
#print axioms GapWords.identify
end GapWords
