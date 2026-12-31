import ChargeLimit.Unseparated

/-! Joint Schwartz kernels with values in the commutative algebra.
Specialization at a character has norm at most one. This also
controls compact subsets of the entire tube uniformly in the
sector, including when the law has no atoms. -/
noncomputable section
open Paper Filter SchwartzKernel FourierTransform
open scoped Topology SchwartzMap FourierTransform
namespace ChargeLimit.Ordered.Separate
open Tubes
theorem bundle {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {k : ℕ} {G : (Fin k → Test) → H} (h : Separate G) :
    ∃ B : 𝓢(Bundle k,ℂ) →L[ℂ] H, ∀ (f : Fin k → Test) (q : 𝓢(Bundle k,ℂ)),
      (∀ x, q x = ∏ j, f j (x j)) → B q = G f := by
  obtain ⟨C,n,hC,hn⟩ := h.estimate
  obtain ⟨A,hA⟩ := exists_kernel h.multi C hC n hn
  let R : 𝓢(Bundle k,ℂ) →L[ℂ] 𝓢(Points k,ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ee X k).symm
  exact ⟨A.comp R,fun f q hq => hA f (R q) (fun x => hq ((ee X k).symm x))⟩

end ChargeLimit.Ordered.Separate

namespace ChargeLimit.Vacua.Family
open Physical Ordered GNS Tubes
variable {T : QuantumTheory} {W : SectorBase T} (F : Family W)
    {k : ℕ} (l : Fin k → Paper.Field)

lemma element_form (a b : Word) (j : Paper.Field) :
    VectorForm (fun f => F.joint.element (a ++ (j,f)::b)) := by
  let A := F.inserted a b j
  let B : Test →L[ℂ] F.joint.algebra := {
    toFun := fun f => F.joint.element (a ++ (j,f)::b)
    map_add' := fun f g => by
      apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro x
      change project W (A (f+g) x) = project W (A f x) + project W (A g x)
      rw [map_add,add_apply,map_add]
    map_smul' := fun z f => by
      apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro x
      change project W (A (z • f) x) = z • project W (A f x)
      rw [map_smul,smul_apply,map_smul]
    cont := (F.continuous_matrix a b j).subtype_mk (fun _ => F.joint.op_mem _)
  }
  exact ⟨B,rfl⟩

theorem character_kernel :
    ∃ A : 𝓢(Bundle k,ℂ) →L[ℂ] F.joint.algebra, ∀ φ : F.Point,
      distribution (F.value φ) l = φ.val.comp A := by
  have hs : Ordered.Separate (fun f => F.joint.element (tuple l f)) := by
    intro v i
    obtain ⟨a,b,he⟩ := split_slot l v i
    simp only [he]
    exact F.element_form a b _
  obtain ⟨A,hA⟩ := hs.bundle
  refine ⟨A,fun φ => ReadsProducts.unique ?_⟩
  intro f q _ hq
  exact congrArg φ.val (hA f q hq)

theorem uniform_joint {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {g : Y → 𝓢(Bundle k,ℂ)} (hg : Continuous g) :
    ∃ C : ℝ, ∀ (φ : F.Point) (y : Y), ‖distribution (F.value φ) l (g y)‖ ≤ C := by
  obtain ⟨A,hA⟩ := F.character_kernel l
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (A.continuous.comp hg).continuousOn
  refine ⟨C,fun φ y => ?_⟩
  rw [hA,ContinuousLinearMap.comp_apply]
  exact (F.joint.contractive φ _).trans (hC y (Set.mem_univ _))

end ChargeLimit.Vacua.Family
