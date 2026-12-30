Exact strict Lean4.32 trust-zero warningsAsError, clean olean and one standard-three-axiom theorem. Actual-normalization finite rectangular unsigned owned Q from prior Gram definition; if each owner fibre exactly81 sites and each transport unitary, then QQ†=I on coarse field, including spin indices and disjoint rows. Actual Transport.cellSite fibre count/actual Q identification proved mathematically; no native literal geometry wrapper claimed. This supplies essential covariance equality for normalized positive/negative contact cancellation. Exact source/log:
78c5da5a8f399770d6527bc7b3f8344d58282be59a5f94306ec2435373b9a267  t06-uv20/donor/Step08UnsignedCoisometry.lean
d0a6f0b8e7552784cf57e1606c32de09b731ca2f0562d35397b6a43d0e0b0395  t06-uv20/donor/Step08UnsignedCoisometry.olean
d6cc30cb89e7914538186dafa4d5fffa8b0544a6ab0708b460a59011177827f8  t06-uv20/donor/step08-unsigned-coisometry-replay.log
import Step08UnsignedCellGram
namespace Paper
open Matrix Complex
open scoped BigOperators
noncomputable section
variable {Cell Site : Type*} [Fintype Cell] [DecidableEq Cell] [Fintype Site] [DecidableEq Site]

omit [Fintype Cell] [DecidableEq Site] in
/-- The actual 81 unitary site transports per cell give coisometry for the
unsigned coefficient 1/9. This is the exact source covariance normalization. -/
theorem unsigned_owned_coisometry (owner : Site → Cell)
    (T : Site → Matrix (Fin 3) (Fin 3) ℂ)
    (hT : ∀ x, T x * (T x)ᴴ=1)
    (hcard : ∀ c : Cell, (Finset.univ.filter fun x => owner x=c).card=81) :
    ownedUnsignedRow owner T * (ownedUnsignedRow owner T)ᴴ=1 := by
  classical
  ext ⟨c,s,a⟩ ⟨d,t,b⟩
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, ownedUnsignedRow, Fintype.sum_prod_type]
  by_cases hcd : c=d
  · subst d
    by_cases hst : s=t
    · subst t
      have hf (x : Site) : (∑ j : Fin 4, ∑ k : Fin 3,
          (if owner x=c ∧ s=j then (1/9:ℂ)*T x a k else 0) *
          star (if owner x=c ∧ s=j then (1/9:ℂ)*T x b k else 0)) =
          if owner x=c then (1/81:ℂ)*(1 : Matrix (Fin 3) (Fin 3) ℂ) a b else 0 := by
        by_cases hx : owner x=c
        · simp only [hx, true_and, if_true]
          rw [Finset.sum_eq_single s]
          · simp only [if_true]
            have e := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M a b) (hT x)
            rw [Matrix.mul_apply] at e
            rw [← e, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [Matrix.conjTranspose_apply]
            norm_num
            ring
          · intro j _ hj
            simp [Ne.symm hj]
          · simp
        · simp [hx]
      simp only [hf]
      rw [← Finset.sum_filter,Finset.sum_const,hcard,nsmul_eq_mul]
      simp [Matrix.one_apply, Prod.ext_iff]
    · have hf (x : Site) (j : Fin 4) (k : Fin 3) :
          (if owner x=c ∧ s=j then (1/9:ℂ)*T x a k else 0) *
          star (if owner x=c ∧ t=j then (1/9:ℂ)*T x b k else 0)=0 := by
        by_cases h : s=j
        · have h' : t≠j := by rw [←h]; exact Ne.symm hst
          simp [h']
        · simp [h]
      change _ = if (c,s,a)=(c,t,b) then (1:ℂ) else 0
      rw [if_neg (fun e => hst (congrArg (fun p : Cell × Fin 4 × Fin 3 => p.2.1) e))]
      exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun j _ =>
        Finset.sum_eq_zero fun k _ => hf x j k
  · have hf (x : Site) (j : Fin 4) (k : Fin 3) :
        (if owner x=c ∧ s=j then (1/9:ℂ)*T x a k else 0) *
        star (if owner x=d ∧ t=j then (1/9:ℂ)*T x b k else 0)=0 := by
      by_cases h : owner x=c
      · have h' : owner x≠d := by rw [h]; exact hcd
        simp [h']
      · simp [h]
    change _ = if (c,s,a)=(d,t,b) then (1:ℂ) else 0
    rw [if_neg (fun e => hcd (congrArg (fun p : Cell × Fin 4 × Fin 3 => p.1) e))]
    exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun j _ =>
      Finset.sum_eq_zero fun k _ => hf x j k

#print axioms unsigned_owned_coisometry
end
end Paper
'Paper.unsigned_owned_coisometry' depends on axioms: [propext, Classical.choice, Quot.sound]
