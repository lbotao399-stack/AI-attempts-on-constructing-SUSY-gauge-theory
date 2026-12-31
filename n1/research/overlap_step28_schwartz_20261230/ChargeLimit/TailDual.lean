import ChargeLimit.ConePairing

/-! Summation by parts in the ordering index. For an interior tube
direction, strict damping holds at every nonzero point of the joint
spectral cone, including its lightlike faces. -/
noncomputable section
open Paper
open scoped InnerProductSpace
namespace ChargeLimit.Tubes
open Ordered
variable {k : ℕ}

def suffix (v : Fin k → X) (n : ℕ) := ∑ i : Fin k, if n ≤ i.val then v i else 0

lemma suffix_succ (v : Fin (k+1) → X) (n : ℕ) :
    suffix v (n+1) = suffix (fun i : Fin k => v i.succ) n := by
  rw [suffix,suffix,Fin.sum_univ_succ]
  simp

lemma strict_prefix (v y : Fin k → X) (b : X)
    (h : ∀ n, weakFuture (suffix v n))
    (hy : ∀ i j, i < j → strictFuture (y j - y i))
    (hb : (∑ i, v i) = 0 ∨ ∀ i, strictFuture (y i-b)) (hv : v ≠ 0) :
    0 < ∑ i, ⟪y i - b,v i⟫_ℝ := by
  induction k generalizing b with
  | zero => exact (hv (funext fun i => Fin.elim0 i)).elim
  | succ k ih =>
    let w (i : Fin k) := v i.succ
    let z (i : Fin k) := y i.succ
    let p := ∑ i, v i
    have hp : weakFuture p := by simpa [suffix,p] using h 0
    have ha : p ≠ 0 → 0 < ⟪y 0-b,p⟫_ℝ := by
      intro hn
      exact cone_pair ((hb.resolve_left hn) 0) hp hn
    have he : ∑ i, ⟪y i - b,v i⟫_ℝ = ⟪y 0-b,p⟫_ℝ + ∑ i, ⟪z i-y 0,w i⟫_ℝ := by
      unfold p
      rw [Fin.sum_univ_succ,Fin.sum_univ_succ v,inner_add_right,inner_sum,add_assoc,
        ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold w z
      rw [← inner_add_left]
      congr 1
      abel
    rw [he]
    by_cases hw : w = 0
    · have hv' : v 0 ≠ 0 := by
        intro hz
        apply hv
        funext i
        cases i using Fin.cases with
        | zero => exact hz
        | succ i => exact congrFun hw i
      have h0 : p ≠ 0 := by
        rw [show p = v 0 + ∑ i, w i from Fin.sum_univ_succ v,hw]
        simpa using hv'
      simpa [hw] using ha h0
    have ht : 0 < ∑ i, ⟪z i-y 0,w i⟫_ℝ := by
      refine ih w z (y 0) (fun n => ?_) (fun i j hij => hy _ _ (Fin.succ_lt_succ_iff.mpr hij))
        (Or.inr fun i => hy _ _ (Fin.succ_pos i)) hw
      rw [show suffix w n = suffix v (n+1) from (suffix_succ v n).symm]
      exact h _
    refine add_pos_of_nonneg_of_pos ?_ ht
    by_cases hz : p = 0
    · simp [hz]
    exact (ha hz).le

def imaginary (z : ComplexPoints k) : Bundle k :=
  WithLp.toLp 2 fun j => WithLp.toLp 2 fun μ => (z j μ).im

lemma imaginary_diff {z : ComplexPoints k} (hz : z ∈ tube k)
    (i j : Fin k) (hij : i < j) : strictFuture (imaginary z j - imaginary z i) := by
  obtain ⟨ht,hp⟩ := hz i j hij
  constructor
  · change 0 < (z j 3).im - (z i 3).im
    rw [Complex.sub_im] at ht
    linarith
  · refine hp.trans_eq ?_
    unfold lorentzForm
    refine Finset.sum_congr rfl fun μ _ => ?_
    change _ = metric μ * ((z j μ).im - (z i μ).im) * ((z j μ).im - (z i μ).im)
    simp only [Complex.sub_im]
    ring

theorem strict_pair {z : ComplexPoints k} (hz : z ∈ tube k)
    {ξ : Bundle k} (hξ : ξ ∈ jointCone k) (hne : ξ ≠ 0) : 0 < ⟪imaginary z,ξ⟫_ℝ := by
  have h (n) : tailSum k n ξ = suffix ξ.ofLp n := tailSum_apply n ξ
  have ht : ∀ n, weakFuture (suffix ξ.ofLp n) := fun n => by
    rw [← h]
    exact (hξ n).2
  have h0 : ∑ i, ξ i = 0 := by simpa [tailSum_apply] using (hξ 0).1 rfl
  have hn : ξ.ofLp ≠ 0 := fun e => hne (by apply WithLp.ofLp_injective; exact e)
  rw [PiLp.inner_apply]
  simpa only [sub_zero] using
    strict_prefix ξ.ofLp (imaginary z).ofLp 0 ht (imaginary_diff hz) (Or.inl h0) hn

end ChargeLimit.Tubes
