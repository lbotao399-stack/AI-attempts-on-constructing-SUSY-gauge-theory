import ChargeLimit.PacketSchwartz
import ChargeLimit.MomentCluster

/-! The dual of a common translation of a suffix is the sum of the
frequencies in that suffix. The cut at zero is the total momentum. -/
noncomputable section
open Paper SchwartzKernel
open scoped SchwartzMap InnerProductSpace
namespace ChargeLimit.Tubes
open Physical Physical.CoreDomain Ordered GNS

variable {k : ℕ}

def diagonal (k n : ℕ) : X →L[ℝ] Bundle k :=
  (ee X k).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin k =>
      if n ≤ i.val then ContinuousLinearMap.id ℝ X else 0)

lemma diagonal_apply (n : ℕ) (a : X) (i : Fin k) :
    diagonal k n a i = if n ≤ i.val then a else 0 := by
  simp only [diagonal,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,ee_symm_apply,ContinuousLinearMap.pi_apply]
  split <;> rfl

def tailSum (k n : ℕ) : Bundle k →L[ℝ] X :=
  ∑ i : Fin k, if n ≤ i.val then
    (ContinuousLinearMap.proj i).comp (ee X k).toContinuousLinearMap else 0

lemma tailSum_apply (n : ℕ) (ξ : Bundle k) :
    tailSum k n ξ = ∑ i : Fin k, if n ≤ i.val then ξ i else 0 := by
  rw [tailSum,sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  split <;> rfl

lemma dual_pair (n : ℕ) (ξ : Bundle k) (a : X) :
    ⟪ξ,diagonal k n a⟫_ℝ = ⟪a,tailSum k n ξ⟫_ℝ := by
  rw [tailSum_apply,inner_sum,PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diagonal_apply]
  split
  · exact real_inner_comm _ _
  · simp

def later (n : ℕ) (a : X) (f : Fin k → Test) (i : Fin k) :=
  if n ≤ i.val then push a 1 (f i) else f i

lemma push_translate (a : X) (f : Test) (x : X) : push a 1 f x = f (x-a) := by
  have he := push_eval a 1 f (x-a)
  rw [lorentz_one,Matrix.one_mulVec,WithLp.toLp_ofLp,add_sub_cancel] at he
  exact he

lemma later_apply (n : ℕ) (a : X) (f : Fin k → Test) (x : Bundle k) :
    productTest (later n a f) x = productTest f (x - diagonal k n a) := by
  simp only [product_apply,PiLp.sub_apply,diagonal_apply,later]
  refine Finset.prod_congr rfl fun i _ => ?_
  split
  · exact push_translate _ _ _
  · rw [sub_zero]

lemma split_later (l : Fin k → Paper.Field) (f : Fin k → Test) (n : ℕ) :
    ∃ u v : Word, (n = 0 → u = []) ∧ ∀ a, tuple l (later n a f) = joined a u v := by
  induction k generalizing n with
  | zero => exact ⟨[],[],fun _ => rfl,fun _ => by simp [tuple,joined,shiftWord]⟩
  | succ k ih =>
    cases n with
    | zero =>
      exact ⟨[],tuple l f,fun _ => rfl,fun a => by
        simp [tuple,later,joined,shiftWord,List.map_ofFn,Function.comp_def]⟩
    | succ n =>
      obtain ⟨u,v,_,he⟩ := ih (fun j => l j.succ) (fun j => f j.succ) n
      refine ⟨(l 0,f 0)::u,v,fun h => by contradiction,fun a => ?_⟩
      have hh (j : Fin k) : later (n+1) a f j.succ = later n a (fun b : Fin k => f b.succ) j := by
        simp [later]
      have hz : later (n+1) a f 0 = f 0 := by simp [later]
      unfold tuple joined at *
      simp only [List.ofFn_succ,hz,hh,he,List.cons_append]

end ChargeLimit.Tubes
