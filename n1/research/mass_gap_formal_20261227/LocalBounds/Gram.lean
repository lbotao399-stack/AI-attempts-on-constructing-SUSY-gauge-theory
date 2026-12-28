import Mathlib.Analysis.InnerProductSpace.Projection

/-!
# Unitary correspondence of two total families

No countability, linear independence or boundedness of the labels is
needed. Both coordinate projections of the closed span of the graph
are onto isometries, even when the original families are redundant.
-/
noncomputable section
open Set Topology Filter
open scoped InnerProductSpace ComplexConjugate
namespace XuGap


set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4300

variable {H K ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

theorem Compose.closed_total [CompleteSpace H] {A : Submodule ℂ H}
    (ha : IsClosed (A : Set H)) (v : ι → H) (incl : ∀ i, v i ∈ A)
    (total : ∀ x : H, (∀ i, ⟪v i,x⟫_ℂ = 0) → x = 0) : A = ⊤ := by
  letI : CompleteSpace A := ha.completeSpace_coe
  refine Submodule.orthogonal_eq_bot_iff.mp (eq_bot_iff.mpr ?_)
  intro x hx
  exact total x fun i => (A.mem_orthogonal x).mp hx _ (incl i)

open Compose

theorem Compose.graph_inner {S : Set (H × K)} {v : H × K}
    (test : ∀ u ∈ S, ⟪u.1,v.1⟫_ℂ = ⟪u.2,v.2⟫_ℂ)
    {u : H × K} (hu : u ∈ (Submodule.span ℂ S).topologicalClosure) :
    ⟪u.1,v.1⟫_ℂ = ⟪u.2,v.2⟫_ℂ := by
  have hs : IsClosed {x : H × K | ⟪x.1,v.1⟫_ℂ = ⟪x.2,v.2⟫_ℂ} :=
    isClosed_eq (continuous_fst.inner continuous_const) (continuous_snd.inner continuous_const)
  refine closure_minimal (s := (Submodule.span ℂ S : Set (H × K))) ?_ hs hu
  intro x hx
  change ⟪x.1,v.1⟫_ℂ = ⟪x.2,v.2⟫_ℂ
  induction hx using Submodule.span_induction with
  | mem x h => exact test x h
  | zero => simp
  | add x y _ _ h₁ h₂ => simp only [Prod.fst_add,Prod.snd_add,inner_add_left,h₁,h₂]
  | smul a x _ h => simp only [Prod.smul_fst,Prod.smul_snd,inner_smul_left,h]

theorem Compose.graph_norm {S : Set (H × K)}
    (test : ∀ u ∈ S, ∀ v ∈ S, ⟪u.1,v.1⟫_ℂ = ⟪u.2,v.2⟫_ℂ)
    {u : H × K} (hu : u ∈ (Submodule.span ℂ S).topologicalClosure) :
    ‖u.1‖ = ‖u.2‖ := by
  have h : ⟪u.1,u.1⟫_ℂ = ⟪u.2,u.2⟫_ℂ := by
    refine graph_inner ?_ hu
    intro x hx
    rw [← inner_conj_symm,← inner_conj_symm (𝕜 := ℂ) x.2 u.2]
    exact congrArg _ (graph_inner (fun y hy => test y hy x hx) hu)
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),norm_eq_sqrt_re_inner (𝕜 := ℂ) u.2,h]

theorem Compose.gram_unitary [CompleteSpace H] [CompleteSpace K]
    (v : ι → H) (w : ι → K)
    (gram : ∀ i j, ⟪v i,v j⟫_ℂ = ⟪w i,w j⟫_ℂ)
    (full : ∀ x : H, (∀ i, ⟪v i,x⟫_ℂ = 0) → x = 0)
    (onto : ∀ x : K, (∀ i, ⟪w i,x⟫_ℂ = 0) → x = 0) :
    ∃ W : H ≃ₗᵢ[ℂ] K, ∀ i, W (v i) = w i := by
  let S := Set.range fun i => (v i,w i)
  let A := (Submodule.span ℂ S).topologicalClosure
  have hA : IsClosed (A : Set (H × K)) := Submodule.isClosed_topologicalClosure _
  letI : CompleteSpace A := hA.completeSpace_coe
  have h (x : A) : ‖x.val.1‖ = ‖x.val.2‖ := by
    refine graph_norm (S := S) ?_ x.property
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact gram i j
  let a : A →ₗᵢ[ℂ] H :=
    { toLinearMap := (LinearMap.fst ℂ H K).comp A.subtype
      norm_map' := fun x => by
        change ‖x.val.1‖ = ‖x.val‖
        rw [Prod.norm_def,h x,max_self] }
  let b : A →ₗᵢ[ℂ] K :=
    { toLinearMap := (LinearMap.snd ℂ H K).comp A.subtype
      norm_map' := fun x => by
        change ‖x.val.2‖ = ‖x.val‖
        rw [Prod.norm_def,h x,max_self] }
  let u (i : ι) : A := ⟨(v i,w i),(Submodule.span ℂ S).le_topologicalClosure
    (Submodule.subset_span ⟨i,rfl⟩)⟩
  have ha : Function.Surjective a := LinearMap.range_eq_top.mp
    (closed_total (A := LinearMap.range a.toLinearMap) a.isometry.isUniformInducing.isComplete_range.isClosed
      v (fun i => ⟨u i,rfl⟩) full)
  have hb : Function.Surjective b := LinearMap.range_eq_top.mp
    (closed_total (A := LinearMap.range b.toLinearMap) b.isometry.isUniformInducing.isComplete_range.isClosed
      w (fun i => ⟨u i,rfl⟩) onto)
  let e := LinearIsometryEquiv.ofSurjective a ha
  let f := LinearIsometryEquiv.ofSurjective b hb
  refine ⟨e.symm.trans f,fun i => ?_⟩
  change f (e.symm (e (u i))) = w i
  rw [e.symm_apply_apply]
  rfl

#print axioms XuGap.Compose.closed_total
#print axioms XuGap.Compose.graph_inner
#print axioms XuGap.Compose.graph_norm
#print axioms XuGap.Compose.gram_unitary
end XuGap
