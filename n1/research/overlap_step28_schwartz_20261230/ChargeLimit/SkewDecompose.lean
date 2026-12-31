import ChargeLimit.SkewPivot

/-! Every alternating matrix on at most twice as many indices as
available slots is a sum of wedges, including the singular cases. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Skew
variable {n ι : Type}

theorem decompose_on [DecidableEq n] [DecidableEq ι] (K : Finset ι)
    {S : Finset n} {A : Matrix n n ℂ} (ha : ∀ i j, A i j = -A j i)
    (hs : ∀ i ∉ S, ∀ j, A i j = 0) (hn : S.card ≤ 2*K.card) :
    ∃ u v : ι → n → ℂ, ∀ i j, A i j = ∑ t ∈ K, wedge (u t) (v t) i j := by
  induction K using Finset.induction_on generalizing A S with
  | empty =>
    have he : S = ∅ := Finset.card_eq_zero.mp (by simpa using hn)
    exact ⟨0,0,fun i j => (hs i (by simp [he]) j).trans Finset.sum_empty.symm⟩
  | @insert t K ht ih =>
    by_cases hz : ∀ i j, A i j = 0
    · exact ⟨0,0,fun i j => by simp [hz,wedge]⟩
    obtain ⟨p,q,hpq⟩ := not_forall.mp hz |>.imp (fun _ h => not_forall.mp h)
    obtain ⟨T,u,v,hT,he⟩ := peel ha hs hpq
    have hb (i j : n) : (A - wedge u v) i j = -(A - wedge u v) j i := by
      rw [Matrix.sub_apply,Matrix.sub_apply,ha i j,wedge_alt u v i j]
      ring
    rw [Finset.card_insert_of_notMem ht] at hn
    obtain ⟨f,g,heq⟩ := ih hb he (by omega)
    refine ⟨Function.update f t u,Function.update g t v,fun i j => ?_⟩
    rw [Finset.sum_insert ht,Function.update_self,Function.update_self,
      ← sub_eq_iff_eq_add',← Matrix.sub_apply,heq i j]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkt : k ≠ t := by rintro rfl; exact ht hk
    rw [Function.update_of_ne hkt,Function.update_of_ne hkt]

theorem decompose [Fintype n] [Fintype ι] {A : Matrix n n ℂ} (ha : Aᵀ = -A)
    (hn : Fintype.card n ≤ 2*Fintype.card ι) :
    ∃ u v : ι → n → ℂ, ∀ i j, A i j = ∑ t, wedge (u t) (v t) i j := by
  classical
  exact decompose_on (Finset.univ : Finset ι) (S:=Finset.univ)
    (fun i j => congrArg (fun B : Matrix n n ℂ => B j i) ha)
    (fun _ h => (h (Finset.mem_univ _)).elim) hn

end ChargeLimit.Skew
