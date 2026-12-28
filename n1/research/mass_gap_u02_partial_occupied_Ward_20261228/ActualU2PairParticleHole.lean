import XuGap.ActualU2ExteriorCAR
import Mathlib.Tactic.FinCases
namespace XuGap.ActualU2PairParticleHole
noncomputable section
open scoped BigOperators
open ActualU2ExteriorCAR
abbrev PairSlot (p:ℕ):=Fin p×Fin 2
abbrev PVec (p:ℕ):=PairSlot p→ℂ
abbrev PFock (p:ℕ):=ExteriorAlgebra ℂ (PVec p)
abbrev PEnd (p:ℕ):=Module.End ℂ (PFock p)
def basisVec {p:ℕ} (i:PairSlot p):PVec p:=Pi.single i 1
def cOp {p:ℕ} (i:PairSlot p):PEnd p:=creation (basisVec i)
def aOp {p:ℕ} (i:PairSlot p):PEnd p:=annihilation (LinearMap.proj i)
def partner {p:ℕ} (i:PairSlot p):PairSlot p:=(i.1,1-i.2)
def pairSign (i:Fin 2):ℂ:=if i=0 then 1 else -1
def xOp {p:ℕ} (plus:Fin p→Bool) (i:PairSlot p):PEnd p:=
  if plus i.1 then pairSign i.2 • cOp (partner i) else aOp i
def yOp {p:ℕ} (plus:Fin p→Bool) (i:PairSlot p):PEnd p:=
  if plus i.1 then pairSign i.2 • aOp (partner i) else cOp i
def anti {p:ℕ} (a b:PEnd p):PEnd p:=a*b+b*a
theorem anti_symm {p:ℕ} (a b:PEnd p):anti a b=anti b a:=by simp [anti,add_comm]
theorem anti_smul {p:ℕ} (c d:ℂ) (a b:PEnd p) : anti (c•a) (d•b)=(c*d)•anti a b := by
  unfold anti
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul,smul_add,mul_comm c d]
theorem ca_anti {p:ℕ} (i j:PairSlot p) : anti (cOp i) (aOp j) =
    (if i=j then 1 else 0:ℂ) • (1:PEnd p) := by
  rw [anti_symm]
  change (annihilation (LinearMap.proj j)).comp (creation (basisVec i))+
    (creation (basisVec i)).comp (annihilation (LinearMap.proj j))=_
  rw [mixed_car]
  simp [basisVec,Pi.single_apply,eq_comm]
  split_ifs <;> rfl
theorem cc_anti {p:ℕ} (i j:PairSlot p) : anti (cOp i) (cOp j)=0 :=
  creation_anti _ _
theorem aa_anti {p:ℕ} (i j:PairSlot p) : anti (aOp i) (aOp j)=0 :=
  annihilation_anti _ _
theorem partner_injective {p:ℕ} : Function.Injective (partner (p:=p)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have ha:a=c:=congrArg Prod.fst h
  have hb:1-b=1-d:=congrArg Prod.snd h
  subst c
  fin_cases b <;> fin_cases d <;> simp_all
theorem pairSign_sq (i:Fin 2) : pairSign i*pairSign i=1 := by fin_cases i <;> simp [pairSign]
theorem xx_anti {p:ℕ} (plus:Fin p→Bool) (i j:PairSlot p) : anti (xOp plus i) (xOp plus j)=0 := by
  have hdist : plus i.1≠plus j.1 → partner i≠j ∧ i≠partner j := by
    intro h
    constructor
    · intro he; exact h (congrArg (fun a=>plus a.1) he)
    · intro he; exact h (congrArg (fun a=>plus a.1) he)
  by_cases hi:plus i.1=true <;> by_cases hj:plus j.1=true <;> simp only [xOp,hi,hj,Bool.false_eq_true,if_true,if_false]
  · rw [anti_smul,cc_anti,smul_zero]
  · have hn : partner i≠j := (hdist (by simp [hi,hj])).1
    rw [show aOp j=(1:ℂ)•aOp j from (one_smul _ _).symm,anti_smul,ca_anti,if_neg hn,zero_smul,smul_zero]
  · have hn : i≠partner j := (hdist (by simp [hi,hj])).2
    rw [anti_symm,show aOp i=(1:ℂ)•aOp i from (one_smul _ _).symm,anti_smul,ca_anti,if_neg (Ne.symm hn),zero_smul,smul_zero]
  · exact aa_anti i j
theorem yy_anti {p:ℕ} (plus:Fin p→Bool) (i j:PairSlot p) : anti (yOp plus i) (yOp plus j)=0 := by
  have hdist : plus i.1≠plus j.1 → partner i≠j ∧ i≠partner j := by
    intro h
    constructor
    · intro he; exact h (congrArg (fun a=>plus a.1) he)
    · intro he; exact h (congrArg (fun a=>plus a.1) he)
  by_cases hi:plus i.1=true <;> by_cases hj:plus j.1=true <;> simp only [yOp,hi,hj,Bool.false_eq_true,if_true,if_false]
  · rw [anti_smul,aa_anti,smul_zero]
  · have hn : partner i≠j := (hdist (by simp [hi,hj])).1
    rw [anti_symm,show cOp j=(1:ℂ)•cOp j from (one_smul _ _).symm,anti_smul,ca_anti,if_neg (Ne.symm hn),zero_smul,smul_zero]
  · have hn : i≠partner j := (hdist (by simp [hi,hj])).2
    rw [show cOp i=(1:ℂ)•cOp i from (one_smul _ _).symm,anti_smul,ca_anti,if_neg hn,zero_smul,smul_zero]
  · exact cc_anti i j
theorem xy_anti {p:ℕ} (plus:Fin p→Bool) (i j:PairSlot p) : anti (xOp plus i) (yOp plus j)=
    (if i=j then 1 else 0:ℂ) • (1:PEnd p) := by
  by_cases hi:plus i.1=true <;> by_cases hj:plus j.1=true <;> simp only [xOp,yOp,hi,hj,Bool.false_eq_true,if_true,if_false]
  · rw [anti_smul,ca_anti]
    by_cases h:i=j
    · subst j
      simp [pairSign_sq]
    · rw [if_neg (partner_injective.ne h),if_neg h,zero_smul,smul_zero]
  · have hn:i≠j := by intro h; subst j; simp_all
    rw [show cOp j=(1:ℂ)•cOp j from (one_smul _ _).symm,anti_smul,cc_anti,smul_zero,if_neg hn,zero_smul]
  · have hn:i≠j := by intro h; subst j; simp_all
    rw [show aOp i=(1:ℂ)•aOp i from (one_smul _ _).symm,anti_smul,aa_anti,smul_zero,if_neg hn,zero_smul]
  · rw [anti_symm,ca_anti]
    simp [eq_comm]
#print axioms anti_symm
#print axioms anti_smul
#print axioms ca_anti
#print axioms cc_anti
#print axioms aa_anti
#print axioms partner_injective
#print axioms pairSign_sq
#print axioms xx_anti
#print axioms yy_anti
#print axioms xy_anti
end
end XuGap.ActualU2PairParticleHole
