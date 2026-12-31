import ChargeLimit.JointBound
import ChargeLimit.SpectralCode
import SchwartzKernel.Kernel

/-! A single tempered distribution for each ordered field list, without
using the theory's continuation, spectral support or vacuum uniqueness. -/
noncomputable section
open Paper Filter SchwartzKernel
open scoped Topology SchwartzMap InnerProductSpace
namespace ChargeLimit.Tubes
open Physical Ordered

variable {k : ℕ} {T : QuantumTheory}

def tuple (l : Fin k → Paper.Field) (f : Fin k → Test) : Word :=
  List.ofFn fun i => (l i,f i)

lemma split_slot (l : Fin k → Paper.Field) (f : Fin k → Test) (i : Fin k) :
    ∃ a b : Word, ∀ g, tuple l (Function.update f i g) = a ++ (l i,g)::b := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero =>
      refine ⟨[],tuple (fun j => l j.succ) (fun j => f j.succ),fun g => ?_⟩
      simp [tuple,List.ofFn_succ]
    | succ i =>
      obtain ⟨a,b,he⟩ := ih (fun j => l j.succ) (fun j => f j.succ) i
      refine ⟨(l 0,f 0)::a,b,fun g => ?_⟩
      have hj (j : Fin k) : Function.update f i.succ g j.succ =
          Function.update (fun n : Fin k => f n.succ) i g j := by
        by_cases e : j = i
        · subst j; simp
        simp [Function.update_of_ne,e]
      unfold tuple at *
      simp only [List.ofFn_succ,Function.update_of_ne (Fin.succ_ne_zero i).symm,hj,he,
        List.cons_append]

variable (W : SectorBase T)

lemma form (a b : Word) (l : Paper.Field) :
    IsForm (fun f => vacuumNumber (kinBase W) (a ++ (l,f)::b)) := by
  let V := kinBase W
  let A := insertion V a l (vec V b)
  let L := (innerSL ℂ (vacuum V)).toLinearMap.comp A
  have ht : Continuous L := continuous_insertion V W.tempered a l (vec V b) (vacuum V)
  refine ⟨⟨L,ht⟩,?_⟩
  funext f
  change ⟪vacuum V, product T a (T.field l f (vec V b))⟫_ℂ = _
  simp only [vacuumNumber,vec,product_append,product,Module.End.mul_apply]
  rfl

theorem moments_separate (l : Fin k → Paper.Field) :
    Separate (fun f => vacuumNumber (kinBase W) (tuple l f)) := by
  intro v i
  obtain ⟨a,b,he⟩ := split_slot l v i
  simp only [he]
  exact form W a b (l i)

abbrev Bundle (k : ℕ) := Pts X k
abbrev Functional (k : ℕ) := 𝓢(Bundle k,ℂ) →L[ℂ] ℂ

def Represents (l : Fin k → Paper.Field) (Φ : Functional k) : Prop :=
  ∀ (f : Fin k → Test) (P : 𝓢(Bundle k,ℂ)), (∀ x, P x = ∏ j, f j (x j)) →
    Φ P = vacuumNumber (kinBase W) (tuple l f)

theorem moment_kernel (l : Fin k → Paper.Field) :
    ∃ Φ : Functional k, Represents W l Φ := by
  have hs := moments_separate W l
  obtain ⟨C,m,hC,hm⟩ := hs.estimate
  obtain ⟨Ψ,hΨ⟩ := exists_kernel hs.multi C hC m hm
  let L : 𝓢(Bundle k,ℂ) →L[ℂ] 𝓢(Points k,ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ee X k).symm
  exact ⟨Ψ.comp L,fun f P hP => hΨ f (L P) (fun x => hP ((ee X k).symm x))⟩

theorem functional_ext {Φ Ψ : Functional k}
    (h : ∀ (f : Fin k → Test) (P : 𝓢(Bundle k,ℂ)),
      (∀ j, HasCompactSupport (⇑(f j))) → (∀ x, P x = ∏ j, f j (x j)) → Φ P = Ψ P) :
    Φ = Ψ := by
  let R : 𝓢(Points k,ℂ) →L[ℂ] 𝓢(Bundle k,ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ee X k)
  have he : Φ.comp R = Ψ.comp R := by
    apply ContinuousLinearMap.ext_on (products_dense X k)
    rintro P ⟨f,hf,hP⟩
    exact h f (R P) hf (fun x => hP (ee X k x))
  ext P
  let Q := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ee X k).symm P
  have hr : R Q = P := by
    ext x
    change P ((ee X k).symm (ee X k x)) = P x
    rw [ContinuousLinearEquiv.symm_apply_apply]
  have ht : Φ (R Q) = Ψ (R Q) := DFunLike.congr_fun he Q
  rwa [hr] at ht

end ChargeLimit.Tubes
