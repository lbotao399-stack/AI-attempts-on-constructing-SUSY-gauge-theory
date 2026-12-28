import XuGap.ActualOriginalLocalLinearWard
import XuGap.ActualFiniteWardRoster
noncomputable section
open Set
namespace XuGap
variable {H ι:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {R:UnitResolution H} (F:ContinuumFields R ι)
/-- Literal compact profile registration of original Operators(8). Both read equations refer to the
same actual ContinuumFields; finite coefficient rows allow the fixed physical spin-frame conversion. -/
structure ActualCompactWardCatalogue where
  q : Fin 2→ι→ι→₀ ℂ
  bar : Fin 2→ι→ι→₀ ℂ
  qParity : ∀ a i j, j∈(q a i).support→F.parity j= !F.parity i
  barParity : ∀ a i j, j∈(bar a i).support→F.parity j= !F.parity i
  qRead : ∀ a i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    gradedDiff (F.susy.Q a) (F.smear i f).act (F.parity i)=
      (q a i).sum (fun j c=>c • (F.smear j f).act)
  barRead : ∀ a i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    gradedDiff (F.susy.bar a) (F.smear i f).act (F.parity i)=
      (bar a i).sum (fun j c=>c • (F.smear j f).act)
omit [CompleteSpace H] in
theorem actualGradedDiff_right_add (Q A B:Module.End ℂ R.smooth) (p:Bool):
    gradedDiff Q (A+B) p=gradedDiff Q A p+gradedDiff Q B p:=by
  cases p <;> simp only [gradedDiff,oddDiff,Bool.false_eq_true,if_true,if_false,mul_add,add_mul] <;> abel
omit [CompleteSpace H] in
theorem actualGradedDiff_right_smul (Q A:Module.End ℂ R.smooth) (p:Bool) (c:ℂ):
    gradedDiff Q (c • A) p=c • gradedDiff Q A p:=by
  cases p <;> simp [gradedDiff,oddDiff,mul_smul_comm,smul_mul_assoc,smul_sub,smul_add]
theorem actualCatalogue_rowFromRead (Q:Module.End ℂ R.smooth)
    (c:ι→ι→₀ ℂ) (hpar:∀ i j,j∈(c i).support→F.parity j= !F.parity i)
    (hread:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
      gradedDiff Q (F.smear i f).act (F.parity i)=(c i).sum (fun j z=>z • (F.smear j f).act))
    {O:Set Momentum} {p:Bool} {A:Module.End ℂ R.smooth} (hA:A∈actualLocalLinearRow F O p):
    gradedDiff Q A p∈actualLocalLinearRow F O (!p):=by
  classical
  induction hA using Submodule.span_induction with
  | mem A hA =>
    obtain ⟨i,f,hf,hfs,hp,rfl⟩:=hA
    rw [←hp,hread i f hf]
    unfold Finsupp.sum
    apply Submodule.sum_mem
    intro j hj
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,f,hf,hfs,hpar i j hj,rfl⟩)
  | zero => simp [gradedDiff,oddDiff]
  | add A B _ _ hA hB =>
    rw [actualGradedDiff_right_add]
    exact Submodule.add_mem _ hA hB
  | smul c A _ hA =>
    rw [actualGradedDiff_right_smul]
    exact Submodule.smul_mem _ c hA
theorem actualCatalogue_qRow (K:ActualCompactWardCatalogue F) (a:Fin 2)
    {O:Set Momentum} {p:Bool} {A:Module.End ℂ R.smooth} (hA:A∈actualLocalLinearRow F O p):
    gradedDiff (F.susy.Q a) A p∈actualLocalLinearRow F O (!p):=
  actualCatalogue_rowFromRead F _ (K.q a) (K.qParity a) (K.qRead a) hA
theorem actualCatalogue_barRow (K:ActualCompactWardCatalogue F) (a:Fin 2)
    {O:Set Momentum} {p:Bool} {A:Module.End ℂ R.smooth} (hA:A∈actualLocalLinearRow F O p):
    gradedDiff (F.susy.bar a) A p∈actualLocalLinearRow F O (!p):=
  actualCatalogue_rowFromRead F _ (K.bar a) (K.barParity a) (K.barRead a) hA
#print axioms XuGap.actualGradedDiff_right_add
#print axioms XuGap.actualGradedDiff_right_smul
#print axioms XuGap.actualCatalogue_rowFromRead
#print axioms XuGap.actualCatalogue_qRow
#print axioms XuGap.actualCatalogue_barRow
end XuGap
