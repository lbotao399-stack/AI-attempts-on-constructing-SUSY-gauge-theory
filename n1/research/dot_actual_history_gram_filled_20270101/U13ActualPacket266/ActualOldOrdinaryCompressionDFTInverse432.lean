import ActualOldOrdinaryVariableAugmentedMaps432
/-! Actual compressed fine-plus/coarse-minus DFT on the literal
old physical compression roster. Same centered spin-preserving
alias transform, restricted to true fine plus and coarse identity. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix
open scoped BigOperators Matrix
set_option maxHeartbeats 1000000

def actualOldOrdinaryCompressionIDFT432(L:ℕ)(p:HistMomentum):
    Matrix (ActualOldOrdinaryCompression432 L) (ActualOldOrdinaryCompression432 L) ℂ:=
  fun a b=>match a,b with
  | .inl f,.inl g=>actualOldOrdinarySpinCellIDFT432 L p f.val g.val
  | .inr f,.inr g=>if f=g then 1 else 0
  | _,_=>0

theorem actualOldOrdinaryCompressionDFTInverse432(L:ℕ)(hL:0<L)(p:HistMomentum):
    actualOldOrdinaryCompressionIDFT432 L p*actualOldOrdinaryCompressionDFT432 L p=1 ∧
    actualOldOrdinaryCompressionDFT432 L p*actualOldOrdinaryCompressionIDFT432 L p=1:=by
  classical
  have h:actualOldOrdinaryCompressionIDFT432 L p*actualOldOrdinaryCompressionDFT432 L p=1:=by
    ext a b
    cases a with
    | inl f=>
      cases b with
      | inl g=>
        simp only [Matrix.mul_apply,actualOldOrdinaryCompressionIDFT432,actualOldOrdinaryCompressionDFT432,
          Fintype.sum_sum_type,mul_zero,Finset.sum_const_zero,add_zero,Matrix.one_apply,Sum.inl.injEq]
        have hfull:=congrFun (congrFun (actualOldOrdinarySpinCellDFTInverse432 L hL p).1 f.val) g.val
        change (∑x:ActualOldOrdinaryFineSpin432 L,actualOldOrdinarySpinCellIDFT432 L p f.val x*
          actualOldOrdinarySpinCellDFT432 L p x g.val)=(if f.val=g.val then 1 else 0) at hfull
        have he:(∑x:ActualOldOrdinaryFinePlus432 L,actualOldOrdinarySpinCellIDFT432 L p f.val x.val*
          actualOldOrdinarySpinCellDFT432 L p x.val g.val)=
          ∑x:ActualOldOrdinaryFineSpin432 L,actualOldOrdinarySpinCellIDFT432 L p f.val x*
            actualOldOrdinarySpinCellDFT432 L p x g.val:=by
          let Q:=ActualOldOrdinaryFineSpin432 L
          let R:=fun x:Q=>x.2.val<2
          let F:=fun x:Q=>actualOldOrdinarySpinCellIDFT432 L p f.val x*
            actualOldOrdinarySpinCellDFT432 L p x g.val
          change (∑x:ActualOldOrdinaryFinePlus432 L,F x.val)=∑x:Q,F x
          have hEq:(Finset.univ:Finset (ActualOldOrdinaryFinePlus432 L))=(Finset.univ:Finset Q).subtype R:=by
            ext q;constructor
            · intro _;exact Finset.mem_subtype.mpr (Finset.mem_univ _)
            · intro _;exact Finset.mem_univ _
          rw [hEq,Finset.sum_subtype_eq_sum_filter]
          refine Finset.sum_subset (Finset.filter_subset _ _) ?_
          intro x _ hx
          have hp:¬x.2.val<2:=by simpa [R] using hx
          have hn:f.val.2≠x.2:=by intro he;apply hp;simpa [←he] using f.property
          simp [F,actualOldOrdinarySpinCellIDFT432,hn]
        rw [he,hfull]
        simp [Subtype.ext_iff]
      | inr g=>simp [Matrix.mul_apply,actualOldOrdinaryCompressionIDFT432,
          actualOldOrdinaryCompressionDFT432,Fintype.sum_sum_type,Matrix.one_apply]
    | inr f=>
      cases b with
      | inl g=>simp [Matrix.mul_apply,actualOldOrdinaryCompressionIDFT432,
          actualOldOrdinaryCompressionDFT432,Fintype.sum_sum_type,Matrix.one_apply]
      | inr g=>simp [Matrix.mul_apply,actualOldOrdinaryCompressionIDFT432,
          actualOldOrdinaryCompressionDFT432,Fintype.sum_sum_type,Matrix.one_apply]
  exact ⟨h,Matrix.mul_eq_one_comm.mp h⟩
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryCompressionDFTInverse432
