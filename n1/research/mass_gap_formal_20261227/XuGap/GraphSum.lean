import XuGap.FieldClosure

/-!
# Locality of a finite linear combination of closed column operators

Use the full intersection of the domains before closing. A symmetry
of the closed graphs need not preserve the original smooth core.
A common dense adjoint domain rules out a vertical part in the limit.
-/
noncomputable section
open scoped InnerProductSpace
open ContinuousLinearMap
namespace XuGap
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {P : H →L[ℂ] H} {Ω : H} {Λ : LocalTests H}

def sumRelation (S : ι → FieldGraph H) (s : Finset ι) (c : ι → ℂ) :
    Submodule ℂ (GraphSpace H) where
  carrier := {v | ∃ y : ι → H, (∀ i, (S i).Rel v.fst (y i)) ∧
    v.snd = ∑ i ∈ s, c i • y i}
  zero_mem' := by
    refine ⟨fun _ => 0,fun i => (S i).space.zero_mem,?_⟩
    change (0 : H) = _
    simp
  add_mem' := by
    rintro v w ⟨y,hy,ey⟩ ⟨z,hz,ez⟩
    refine ⟨fun i => y i + z i,fun i => (S i).space.add_mem (hy i) (hz i),?_⟩
    change v.snd + w.snd = _
    simp only [ey,ez,smul_add,Finset.sum_add_distrib]
  smul_mem' := by
    rintro a v ⟨y,hy,ey⟩
    refine ⟨fun i => a • y i,fun i => (S i).space.smul_mem a (hy i),?_⟩
    change a • v.snd = _
    rw [ey,Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

variable {S : ι → FieldGraph H} {D : Submodule ℂ H} (s : Finset ι) (c : ι → ℂ)

theorem sumRelation_dual {u : H} {z : ι → H} (hz : ∀ i, (S i).Dual u (z i))
    (v : GraphSpace H) (hv : v ∈ (sumRelation S s c).topologicalClosure) :
    ⟪v.snd,u⟫_ℂ = ⟪v.fst,∑ i ∈ s, star (c i) • z i⟫_ℂ := by
  have he := WithLp.prod_continuous_equiv 2 H H
  have hl : Continuous (fun w : GraphSpace H => ⟪w.snd,u⟫_ℂ) := he.snd.inner continuous_const
  have hr : Continuous (fun w : GraphSpace H => ⟪w.fst,∑ i ∈ s, star (c i) • z i⟫_ℂ) :=
    he.fst.inner continuous_const
  refine closure_minimal (s := (sumRelation S s c : Set (GraphSpace H))) ?_
    (isClosed_eq hl hr) hv
  rintro w ⟨y,hy,ey⟩
  change ⟪w.snd,u⟫_ℂ = _
  rw [ey,sum_inner,inner_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [inner_smul_left,inner_smul_right,hz i _ _ (hy i)]
  rfl

def AdjointCore (D : Submodule ℂ H) (S : ι → FieldGraph H) : Prop :=
  ∀ i, ∀ x : D, ∃ z, (S i).Dual x z

variable (d : Dense (D : Set H)) (a : AdjointCore D S)

def sumGraph (d : Dense (D : Set H)) (a : AdjointCore D S) : FieldGraph H where
  space := (sumRelation S s c).topologicalClosure
  closed := (sumRelation S s c).isClosed_topologicalClosure
  single y hy := by
    apply d.eq_zero_of_inner_left (𝕜 := ℂ)
    intro x
    choose z hz using fun i => a i x
    have h := sumRelation_dual s c hz _ hy
    change ⟪y,(x : H)⟫_ℂ = ⟪(0 : H),∑ i ∈ s, star (c i) • z i⟫_ℂ at h
    rwa [inner_zero_left] at h

theorem sumGraph_stable {U V : H →L[ℂ] H} (h : ∀ i, (S i).Stable U V) :
    (sumGraph s c d a).Stable U V := by
  have he := WithLp.prod_continuous_equiv 2 H H
  have hc : Continuous (graphAction U V) :=
    (WithLp.prod_continuous_equiv_symm 2 H H).comp
      ((U.continuous.comp he.fst).prodMk (V.continuous.comp he.snd))
  let M := sumRelation S s c
  have hi : Set.MapsTo (graphAction U V) M (sumGraph s c d a).space := by
    rintro v ⟨y,hy,ey⟩
    apply M.le_topologicalClosure
    refine ⟨fun i => V (y i), fun i => h i _ _ (hy i), ?_⟩
    change V v.snd = _
    rw [ey,map_sum]
    simp only [map_smul]
  have hs : closure (M : Set (GraphSpace H)) ⊆
      graphAction U V ⁻¹' ((sumGraph s c d a).space : Set (GraphSpace H)) :=
    closure_minimal hi ((sumGraph s c d a).closed.preimage hc)
  exact fun x y hxy => hs (show graphPair x y ∈ (sumGraph s c d a).space from hxy)

variable [CompleteSpace H]

def columnSum (B : ι → CompactColumn P Ω Λ) (d : Dense (D : Set H))
    (h : AdjointCore D (fun i => (B i).graph)) : CompactColumn P Ω Λ where
  graph := sumGraph s c d h
  localGraph p hp := ⟨sumGraph_stable s c d h (fun i => ((B i).localGraph p hp).1),
    sumGraph_stable s c d h (fun i => ((B i).localGraph p hp).2)⟩
  B := ∑ i ∈ s, c i • (B i).B
  z := ∑ i ∈ s, star (c i) • (B i).z
  column v := by
    apply (sumRelation (fun i => (B i).graph) s c).le_topologicalClosure
    refine ⟨fun i => (B i).B v, fun i => (B i).column v, ?_⟩
    change (∑ i ∈ s, c i • (B i).B) v = _
    simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply]
  vacuum x y hy := sumRelation_dual s c (fun i => (B i).vacuum) (graphPair x y) hy

#print axioms XuGap.sumRelation_dual
#print axioms XuGap.sumGraph_stable

end XuGap
