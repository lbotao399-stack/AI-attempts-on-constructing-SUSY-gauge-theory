import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith

/-! Reconstructed from prior candidate after executor reboot and corrected for
Lean 4.32. Actual same-bank global owner
contraction with unique common physical outgoing column assignment; local
actual Q/M budget remains a quantitative supplier. -/
set_option maxHeartbeats 600000
namespace XuGap.ActualThermalGlobalOwnerContraction851
open scoped BigOperators Matrix
noncomputable section
variable {I J O:Type} [Fintype I] [Fintype J] [Fintype O] [DecidableEq O]

def ownerPart (owner:I→O)(o:O)(x:I→ℝ):I→ℝ := fun i=>if owner i=o then x i else 0

def sqNorm (x:I→ℝ):ℝ := ∑ i,(x i)^2

def quad (Q:Matrix I I ℝ)(x:I→ℝ):ℝ := ∑ i,∑ k,x i*Q i k*x k

def outSq (M:Matrix I J ℝ)(x:I→ℝ):ℝ := ∑ j,(∑ i,M i j*x i)^2

def InputBlock (owner:I→O)(Q:Matrix I I ℝ):Prop :=
  ∀ i k,owner i≠owner k→Q i k=0

/-- Outgoing actual W column belongs to at most one genuine prejoined
owner, none means outside entire physical output roster. -/
def OutputBlock (owner:I→O)(outOwner:J→Option O)(M:Matrix I J ℝ):Prop :=
  ∀ i j,outOwner j≠some (owner i)→M i j=0

theorem inputNorm_parts (owner:I→O)(x:I→ℝ):
    (∑ o,sqNorm (ownerPart owner o x))=sqNorm x:=by
  unfold sqNorm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have h:∀ o:O,(ownerPart owner o x i)^2=if owner i=o then (x i)^2 else 0 := by
    intro o; by_cases ho:owner i=o <;> simp [ownerPart,ho]
  simp_rw [h]
  simp

theorem quad_parts (owner:I→O)(Q:Matrix I I ℝ)(hQ:InputBlock owner Q)(x:I→ℝ):
    (∑ o,quad Q (ownerPart owner o x))=quad Q x:=by
  unfold quad
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hik:owner i=owner k
  · have h:∀ o:O,ownerPart owner o x i*Q i k*ownerPart owner o x k =
        if owner i=o then x i*Q i k*x k else 0 := by
      intro o
      by_cases ho:owner i=o
      · have hk:owner k=o:=hik.symm.trans ho
        simp [ownerPart,ho,hk]
      · have hk:owner k≠o:=fun hh=>ho (hik.trans hh)
        simp [ownerPart,ho,hk]
    simp_rw [h]
    simp
  · rw [hQ i k hik]
    simp

omit [Fintype J] [Fintype O] in
theorem outColumn_part (owner:I→O)(outOwner:J→Option O)(M:Matrix I J ℝ)
    (hM:OutputBlock owner outOwner M)(x:I→ℝ)(o:O)(j:J):
    ∑ i,M i j*ownerPart owner o x i =
      if outOwner j=some o then ∑ i,M i j*x i else 0 := by
  by_cases hj:outOwner j=some o
  · rw [if_pos hj]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi:owner i=o
    · simp [ownerPart,hi]
    · have hm:M i j=0:=hM i j (by intro hc; exact hi (Option.some.inj (hc.symm.trans hj)))
      simp [hm]
  · rw [if_neg hj]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi:owner i=o
    · have hm:M i j=0:=hM i j (by intro hc; exact hj (hc.trans (congrArg some hi)))
      simp [hm]
    · simp [ownerPart,hi]

theorem outSq_parts (owner:I→O)(outOwner:J→Option O)(M:Matrix I J ℝ)
    (hM:OutputBlock owner outOwner M)(x:I→ℝ):
    (∑ o,outSq M (ownerPart owner o x))=outSq M x:=by
  unfold outSq
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [outColumn_part owner outOwner M hM x]
  cases hj:outOwner j with
  | none =>
    have hz:∀ i,M i j=0:=fun i=>hM i j (by simp [hj])
    simp [hz]
  | some o =>
    have he:∀ o':O,(if some o=some o' then ∑ i,M i j*x i else 0)^2=
        if o=o' then (∑ i,M i j*x i)^2 else 0:=by
      intro o'; by_cases ho:o=o' <;> simp [ho]
    change (∑ o':O,(if some o=some o' then ∑ i,M i j*x i else 0)^2)=
      (∑ i,M i j*x i)^2
    calc
      _ = ∑ o':O,if o=o' then (∑ i,M i j*x i)^2 else 0 :=
        Finset.sum_congr rfl (fun o' _=>he o')
      _ = _ := by simp

theorem global_owner_contraction (owner:I→O)(outOwner:J→Option O)
    (Q:Matrix I I ℝ)(M:Matrix I J ℝ)(hQ:InputBlock owner Q)
    (hM:OutputBlock owner outOwner M)
    (hloc:∀ o x, quad Q (ownerPart owner o x)+outSq M (ownerPart owner o x)≤sqNorm (ownerPart owner o x))
    (x:I→ℝ):quad Q x+outSq M x≤sqNorm x:=by
  rw [←quad_parts owner Q hQ x,←outSq_parts owner outOwner M hM x,←inputNorm_parts owner x,
    ←Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun o _=>hloc o x)

end
end XuGap.ActualThermalGlobalOwnerContraction851
#print axioms XuGap.ActualThermalGlobalOwnerContraction851.quad_parts
#print axioms XuGap.ActualThermalGlobalOwnerContraction851.outColumn_part
#print axioms XuGap.ActualThermalGlobalOwnerContraction851.outSq_parts
#print axioms XuGap.ActualThermalGlobalOwnerContraction851.global_owner_contraction
