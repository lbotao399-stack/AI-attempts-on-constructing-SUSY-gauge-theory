import TargetGenerationSeeds.Completion

/-! Sufficient condition before any selections. A fixed expression modulo fitted columns that eventually vanish includes, in particular, an algebraic generating family of the complementary subspace. -/

namespace TargetGenerationSeeds
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology
open TargetProductBridge
open TargetGenerationWords TargetBareDifferences
open scoped SchwartzMap ContDiff
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
  {ref : (Field → ℂ) →ₗ[ℂ] Bare} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {π : X.R →ₗ[ℂ] V}
variable {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ} {W' : Word V → ℂ}
variable {F : Seeds} {A : ℕ → Set V} {M : Submodule ℂ V} {L : Bare →ₗ[ℂ] V}
  {s : V →ₗ[ℂ] TargetBareDifferences.Pair} {D' : Fin 4 → V →ₗ[ℂ] V}
open TargetBareClover (reference project maps project_range project_idem)
open TargetLabelMotion (Index reduce remainder)
variable {K : Submodule ℂ V} {a : Words.SmearedLaws W'}
open TargetBareClover (orbit complete mixtures allowed)
variable {J : Set (List Letter)}
open TargetBareTransport (words)
open TargetBareSeeds (embedSeed embed_bare embed_target embedded_adjoint seed_limit pull)
variable {Y : RawArray p N Z} {κ : Bare →ₗ[ℂ] Y.R}
  {B : ℕ → Set Y.R} {o : Ops V} {d : ℕ → ℝ} {T : ℕ → Word V → ℂ}
variable (k : IsBare Y (mixtures F) κ) (h : IsBare X (family p N F) ι)
variable {I : Type} [Fintype I] {v : Bare} {x : I → Bare} {C0 : Set (I → ℂ)} {U : Set Bare}
variable {G : ℕ → Set Bare}
open TargetBareClover (orbit_fixed orbit_allowed complete_allowed away on_columns)
variable {f : Fits}
theorem finite_expression {S : Set Bare} {w : Bare} (b : w ∈ Submodule.span ℂ S) :
    ∃ (q : ℕ) (x : Fin q → Bare) (r : Fin q → ℂ),
      (∀ i, x i ∈ S) ∧ ∑ j, r j • x j = w := by
  obtain ⟨g,t,sub,_,eq⟩ := Submodule.mem_span_iff_exists_finset_subset.mp b
  let e := (Fintype.equivFin ↥t).symm
  refine ⟨_,fun i => (e i).val,fun i => g (e i),fun i => sub (e i).property,?_⟩
  exact (Equiv.sum_comp e (fun a : ↥t => g a • (a : Bare))).trans
    ((Finset.sum_coe_sort t (fun a => g a • a)).trans eq)

theorem preselect (hφ : StrictMono φ) (hψ : StrictMono ψ)
    (b : ∀ l, ∃ w ∈ Submodule.span ℂ (offered G), ∀ᶠ m in atTop, ∀ᶠ n in atTop,
      mixtures F m n (extra l) = mixtures F m n w) : fits F φ ψ G := by
  intro l
  obtain ⟨w,hw,e⟩ := b l
  obtain ⟨q,x,r,mem,rfl⟩ := finite_expression hw
  refine ⟨q,x,‖r‖,mem,?_⟩
  unfold occurs
  apply Eventually.frequently
  filter_upwards [hψ.tendsto_atTop.eventually e] with m hm
  apply Eventually.frequently
  filter_upwards [hφ.tendsto_atTop.eventually hm] with n hn
  refine ⟨r,Metric.mem_closedBall.mpr (by simp),?_⟩
  simpa only [map_sum,map_smul] using hn

theorem of_span (F : Seeds) (hφ : StrictMono φ) (hψ : StrictMono ψ)
    (b : LinearMap.ker (project maps) ≤ Submodule.span ℂ (⋃ i, G i)) :
    fits F φ ψ G := by
  apply preselect hφ hψ
  intro l
  have mem : extra l ∈ LinearMap.ker (project maps) := off_in _
  exact ⟨extra l,Submodule.span_mono Set.subset_union_right (b mem),
    .of_forall fun _ => .of_forall fun _ => rfl⟩

end
end TargetGenerationSeeds

#print axioms TargetGenerationSeeds.finite_expression
#print axioms TargetGenerationSeeds.preselect
#print axioms TargetGenerationSeeds.of_span
