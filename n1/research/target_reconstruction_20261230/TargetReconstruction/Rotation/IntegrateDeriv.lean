import TargetReconstruction.Rotation.IntegrateMotion
import TargetReconstruction.Rotation.IntegrateJoint
import TargetReconstruction.Rotation.IntegrateAxes

/-! # The differential along the lifted rotation at the identity -/

namespace TargetReconstruction.Rotation.Integration
open Matrix Paper Complex
open scoped ComplexConjugate ContDiff Topology
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {a b : ℝ → SL2} {k : ℕ} {ρ σ : Fin 4}
  {T : Fin 4 → Fin 4 → V} {S : Fin 4 → Fin 4 → V → V} {n : Fin 4 → Fin 4 → V → ℂ}

private def pos (i : Fin k) (μ : Fin 4) : Params k := (Pi.single i (axis μ), 0)
private def lab (i : Fin k) : Params k := (0, Pi.single i 1)

private lemma parts (x : Fin k → Space) :
    ((fun i => speed ρ σ (x i)), (1 : Fin k → ℝ)) =
      ∑ i, (x i ρ • pos i σ - x i σ • pos i ρ + lab i) := by
  apply Prod.ext
  · funext j
    rw [Prod.fst_sum, Finset.sum_apply, Finset.sum_eq_single j]
    · simp [pos, lab, speed]
    · intro i _ e
      simp [pos, lab, Ne.symm e]
    · simp
  · funext j
    simp [Prod.snd_sum, Finset.sum_apply, pos, lab, Pi.single_apply]

private lemma line {f : Params k → ℂ} {p : Params k} (df : DifferentiableAt ℝ f p)
    (v : Params k) : HasDerivAt (fun t : ℝ => f (p + t • v)) (fderiv ℝ f p v) 0 := by
  have l : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using! ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p
  have d := (show DifferentiableAt ℝ f (p + (0:ℝ) • v) by simpa using df).hasFDerivAt
  simpa only [Function.comp_def, zero_smul, add_zero] using! d.comp_hasDerivAt 0 l

private lemma fixed (ha : Circle a) (hb : Circle b) (o : Ops V) (v : V) :
    o.rot (a 0, b 0) v = v := by
  rw [ha.zero, hb.zero]
  change o.rot 1 v = v
  rw [map_one]
  rfl

set_option maxHeartbeats 800000 in
lemma atZero (h : RightAngles o G) (l : StressLaws o G T S n)
    (ne : ρ ≠ σ) (ha : Circle a) (hb : Circle b)
    (turn : ∀ t, Turns (a t) (b t) (planar ρ σ t))
    {x : Fin k → Space} (hx : Function.Injective x) (u : Fin k → V) :
    HasDerivAt (fun t => G k (fun j => move ρ σ t (x j))
      (fun j => o.rot (a t, b t) (u j))) (infinitesimal G S ρ σ x u) 0 := by
  let F := joint o G a b u
  let p : Params k := (x,0)
  let D := fderiv ℝ F p
  have df : DifferentiableAt ℝ F p := jointDiff h u hx ha.diff hb.diff
  have dpos (i : Fin k) (μ : Fin 4) : D (pos i μ) =
      deriv (fun t : ℝ => G k (Function.update x i (x i + t • EuclideanSpace.single μ 1)) u) 0 := by
    have e (t : ℝ) : F (p + t • pos i μ) =
        G k (Function.update x i (x i + t • EuclideanSpace.single μ 1)) u := by
      have e1 : x + t • (Pi.single i (axis μ) : Fin k → Space) =
          Function.update x i (x i + t • axis μ) := by
        funext j
        by_cases hj : j = i <;> simp [hj]
      simp [F, joint, p, pos, fixed ha hb, e1]
      rfl
    exact (show HasDerivAt (fun t : ℝ => G k
      (Function.update x i (x i + t • EuclideanSpace.single μ 1)) u) (D (pos i μ)) 0 by
        simpa only [e] using! line df (pos i μ)).deriv.symm
  have dlab (i : Fin k) : D (lab i) = G k x (Function.update u i (S ρ σ (u i))) := by
    have gen := l.generator ρ σ ne a b ha.zero hb.zero (fun t => ⟨ha.unitary t,hb.unitary t⟩)
      (fun i j => ⟨ha.diff i j,hb.diff i j⟩) turn (u i) k i u x hx
    have e (t : ℝ) : F (p + t • lab i) =
        G k x (Function.update u i (o.rot (a t, b t) (u i))) := by
      simp only [F, joint, p, lab, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_zero, add_zero, zero_add]
      apply congrArg (G k x)
      funext j
      by_cases hj : j = i <;> simp [hj, fixed ha hb]
    have d := line df (lab i)
    simp only [e] at d
    exact d.unique gen
  have dd : D ((fun i => speed ρ σ (x i)), 1) = infinitesimal G S ρ σ x u := by
    rw [parts, map_sum]
    simp only [map_add, map_sub, map_smul, dpos, dlab, Complex.real_smul, infinitesimal]
  let path : ℝ → Params k := fun t => ((fun j => move ρ σ t (x j)), fun _ => t)
  have dp : HasDerivAt path ((fun i => speed ρ σ (x i)), 1) 0 :=
    (hasDerivAt_pi.mpr (fun i => moveDeriv ne (x i))).prodMk
      (hasDerivAt_pi.mpr (fun _ => hasDerivAt_id' 0))
  have ep : path 0 = p := by simp [path, p, moveZero ne]; rfl
  have d := (show DifferentiableAt ℝ F (path 0) by rw [ep]; exact df).hasFDerivAt.comp_hasDerivAt 0 dp
  rw [ep] at d
  rw [← dd]
  exact d

end
end TargetReconstruction.Rotation.Integration

