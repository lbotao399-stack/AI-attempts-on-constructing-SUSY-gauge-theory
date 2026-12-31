import ChargeLimit.BlockFields
import ChargeLimit.MomentAxioms

/-! The norm-closed span of translation differences has codimension
one inside each block. Only the aggregate representation is used to
choose the approximating differences. -/
noncomputable section
open Paper Filter
open scoped Topology InnerProductSpace
namespace ChargeLimit.Vacua
open Physical GNS GNS.Realization
variable {T : QuantumTheory} (W : SectorBase T)

theorem project_differences (x : T.H) :
    ∃ d : ℕ → Formal, (∀ n, d n ∈ differences) ∧
      Tendsto (fun n => evaluation (kinBase W) (d n)) atTop (𝓝 (x-(project W x:T.H))) := by
  let R := Realization.space W
  have hu := Realization.invariant (kinBase W)
  have he : R.movedᗮ = Fixed W := by
    apply SetLike.ext
    intro y
    rw [R.fixed_iff hu]
    exact forall_congr' fun a => by rw [Realization.intertwine]; rfl
  have hm : x-(project W x:T.H) ∈ R.moved.topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure,he]
    exact (Fixed W).sub_starProjection_mem_orthogonal x
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp
    (show x-(project W x:T.H) ∈ closure ((differences.map (evaluation (kinBase W))) : Set T.H) from hm)
  change ∀ n, ∃ v, v ∈ differences ∧ evaluation (kinBase W) v = u n at hu
  choose d hd he using hu
  exact ⟨d,hd,ht.congr' (Eventually.of_forall fun n => (he n).symm)⟩

namespace Frame
variable {W} [FiniteDimensional ℂ (Fixed W)] (F : Frame W) (i : Size W)

lemma L_projection (x : T.H) :
    F.L i (project W x) = ⟪F.L i T.vacuum,F.L i x⟫_ℂ • F.L i T.vacuum := by
  have hf : F.Q i (F.e i) = (F.e i:T.H) := by
    rw [F.on_fixed,inner_self_eq_norm_sq_to_K,F.e.orthonormal.norm_eq_one]
    simp
  rw [F.L_vacuum,L,smul_apply,smul_apply,F.on_fixed,inner_smul_right,← F.self,hf,
    smul_smul]
  rw [project,(translations W).inner_P]

theorem ergodic : Ergodic (entry (F.number i)) := by
  intro u ε hε
  let V := kinBase W
  let y := evaluation V u
  let v := center (entry (F.number i)) u
  obtain ⟨d,hd,ht⟩ := project_differences W y
  have he : F.L i (y-(project W y:T.H)) = F.L i (evaluation V v) := by
    rw [map_sub,F.L_projection]
    simp only [v,center,map_sub,map_smul,F.gram_eq,evaluation_ket]
    rfl
  have hs := ((F.L i).continuous.tendsto _).comp ht
  rw [he] at hs
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp hs _ hε).exists
  refine ⟨d n,hd n,?_⟩
  rw [F.gram_eq]
  change RCLike.re ⟪F.L i (evaluation V (v-d n)),F.L i (evaluation V (v-d n))⟫_ℂ < _
  rw [inner_self_eq_norm_sq,sq_lt_sq₀ (norm_nonneg _) hε.le,map_sub,map_sub,← dist_eq_norm,
    dist_comm]
  exact hn

theorem axioms (ha : Antisymmetric T) (hs : SpectrumCondition T) : MomentAxioms (F.number i) :=
  ⟨⟨F.fields i ha,F.symmetric_state i,F.energy i ha hs⟩,F.ergodic i⟩

end Frame
end ChargeLimit.Vacua
