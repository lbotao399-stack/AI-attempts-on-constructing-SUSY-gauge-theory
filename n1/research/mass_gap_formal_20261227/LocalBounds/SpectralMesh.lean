import LocalBounds.SpectralRealization
import LocalBounds.Mesh
import LocalBounds.Space

/-!
# A common forward mesh and its reflected mesh

The cutoff representations act as the identity above the energy
threshold. Fold this complement to zero frequency. Use the actual
joint chart on the band. The same forward approximants serve in
the two momentum limits and in both sides of the shrinking Ward test.
-/
noncomputable section
open Filter Topology Set Classical MeasureTheory
open scoped InnerProductSpace
namespace XuGap
open Spectral Compose

set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 150000
variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace X] {ν : Measure X} {S : Model H ν} {E : ℝ}

private def clip (E : ℝ) (p : Four) : Momentum :=
  if p.1 ≤ E then covector p else 0

private theorem clip_meas (E : ℝ) : Measurable (clip E) :=
  Measurable.ite (measurableSet_le measurable_fst measurable_const)
    covector.continuous.measurable measurable_const

private theorem clip_phase (E : ℝ) (x : Spacetime) (p : Four) :
    D2.phase x (clip E p) = if p.1 ≤ E then Spectral.phase (Spectral.split x) p else 1 := by
  by_cases hp : p.1 ≤ E
  · rw [clip,if_pos hp,if_pos hp,D2.phase,pairing]
    rfl
  · simp [clip,hp,D2.phase]

theorem Compose.forward_mesh (B : Boosts S) (hE : 0 < E) :
    ∃ u : ℕ → D2.Mesh H E, (∀ n i, (u n).p i ∈ cap E) ∧
      (∀ n x, ‖(u n).atX x‖ ≤ 1) ∧
      ∀ x, Tendsto (fun n => (u n).atX x) atTop (𝓝 ((B.tr E).L x)) := by
  refine mesh_limit S.W (clip E ∘ S.k) univ (fun K => S.proj (clip E ⁻¹' K))
    (cap_compact E) (fun _ hp => cap_bound hp) ?_ ?_ _ ?_
  · intro v
    filter_upwards [B.cone v] with a ha _
    refine ha.imp_left fun hc => ?_
    simp only [Function.comp_apply,clip]
    split
    · exact cap_mem hc ‹_›
    · simp [cap,hE.le]
  · intro K hk v
    simpa only [Set.mem_preimage,mem_univ,true_and,Function.comp_apply] using
      S.proj_apply (hk.preimage (clip_meas E)) v
  · intro x v
    simp only [mem_univ,if_true,Function.comp_apply,clip_phase]
    exact S.L_apply _ _ v

private def reflected (u : D2.Mesh H E) : D2.Mesh H E where
  count := u.count
  p i := -u.p i
  B := u.B
  band i := by rw [norm_neg]; exact u.band i

private theorem reflect_read (u : D2.Mesh H E) (x : Spacetime) :
    (reflected u).atX x = u.atX (-x) := by
  simp only [D2.Mesh.atX,reflected,D2.phase,map_neg,inner_neg_left,inner_neg_right]

theorem Compose.both_meshes (B : Boosts S) (hE : 0 < E) :
    Nonempty (D2.Resolution (B.tr E) E) := by
  obtain ⟨u,_,bound,lim⟩ := forward_mesh B hE
  refine ⟨⟨u,fun n => reflected (u n),bound,?_,lim,?_⟩⟩
  · intro n x
    rw [reflect_read]
    exact bound _ _
  · intro x
    have h : (B.tr E).R x = (B.tr E).L (-x) := by
      change S.L E (-Spectral.split x) = S.L E (Spectral.split (-x))
      rw [map_neg]
    simp only [reflect_read,h]
    exact lim (-x)

#print axioms XuGap.Compose.forward_mesh
#print axioms XuGap.Compose.both_meshes
end XuGap
