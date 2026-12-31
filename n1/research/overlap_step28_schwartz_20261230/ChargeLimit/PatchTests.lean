import ChargeLimit.PatchIdentity
import ChargeLimit.FiniteRegular

/-! The test subspace that one can read using a single ordered
smearing in a given region. All quantifiers here are independent
of the measured data. -/
noncomputable section
open Paper MeasureTheory Filter
open scoped SchwartzMap
namespace ChargeLimit.Reconstruction
open Ordered Tubes
variable {k : ℕ} {U : Set (Points k)} {f g : 𝓢(Points k,ℂ)}

lemma InPatch.zero (U : Set (Points k)) : InPatch U 0 := by
  have hz : tsupport (⇑(0 : 𝓢(Points k,ℂ))) = ∅ := by
    change tsupport (0 : Points k → ℂ) = _
    simp [tsupport]
  simp [InPatch,TimeOrdered,HasCompactSupport,hz]

lemma InPatch.add (hf : InPatch U f) (hg : InPatch U g) : InPatch U (f+g) := by
  have hs : tsupport (f+g) ⊆ tsupport f ∪ tsupport g := tsupport_add _ _
  exact ⟨⟨hf.1.1.add hg.1.1,hs.trans (Set.union_subset hf.1.2 hg.1.2)⟩,
    hs.trans (Set.union_subset hf.2 hg.2)⟩

lemma InPatch.smul (hf : InPatch U f) (z : ℂ) : InPatch U (z • f) := by
  have hs : tsupport (z • f) ⊆ tsupport f := tsupport_smul_subset_right (fun _ => z) _
  exact ⟨⟨(show IsCompact (tsupport f) from hf.1.1).of_isClosed_subset
    (isClosed_tsupport _) hs,hs.trans hf.1.2⟩,hs.trans hf.2⟩

lemma restricted_integrable (l : Fin k → Paper.Field) {F : Functional k} (h : Restricted F)
    (hf : TimeOrdered f) : Integrable (fun x => f x * factor l * continuation F (Paper.euclidean x)) := by
  let A : ∀ n : ℕ, (Fin n → Paper.Field) → ComplexPoints n → ℂ :=
    Function.update (fun _ _ _ => 0) k (fun _ => continuation F)
  have hp : Provides (projected A) l (continuation F) := by
    refine ⟨h.holomorphic,fun u _ => ?_⟩
    change project l (A k l) u = _
    simp [A]
  exact project_integrable hp hf

def readable (U : Set (Points k)) (l : Fin k → Paper.Field) :
    Submodule ℂ 𝓢(Bundle k,ℂ) where
  carrier := {φ | ∃ f : 𝓢(Points k,ℂ), InPatch U f ∧
    ∀ F : Functional k, Restricted F → F φ = project l (continuation F) f}
  zero_mem' := ⟨0,InPatch.zero _,by intro F _; simp [project]⟩
  add_mem' := by
    rintro φ ψ ⟨f,hf,he⟩ ⟨g,hg,hd⟩
    refine ⟨f+g,hf.add hg,fun F h => ?_⟩
    rw [map_add,he F h,hd F h]
    simp only [project,add_apply,add_mul]
    rw [integral_add (restricted_integrable l h hf.1) (restricted_integrable l h hg.1)]
  smul_mem' := by
    rintro z φ ⟨f,hf,he⟩
    refine ⟨z • f,hf.smul z,fun F h => ?_⟩
    rw [map_smul,he F h,smul_eq_mul]
    simp only [project,smul_apply,smul_eq_mul,mul_assoc]
    rw [integral_const_mul]

end ChargeLimit.Reconstruction
