import ActualEvenRealPromotion
import ActualEvenArith
import ActualEvenContourPortfolio
import YM.CF.Vp929.Pre.Cordial
set_option autoImplicit false
noncomputable section
namespace YM.CF.Py.Rate
open Lattice Wilson Finset RG Larch Vow Ione Scree Skye
open YM.CF.Larch.EvenSource YM.CF.Vow.EvenSource YM.CF.Scree.EvenSource
open scoped BigOperators Classical
variable {n:Side}
lemma packedEvenScale (P:BudgetPoint)(h a b r:ℝ)(F:Cusp n)
    (u:PackedEven P h a F b):PackedEven P h a (r•F) (|r|*b):=by
  obtain ⟨x,y,v⟩:=u
  refine ⟨fun i=>|r|*x i,⟨fun i=>mul_nonneg (abs_nonneg r) (y.1 i),fun i D g t=>?_⟩,fun o=>?_⟩
  · simpa only [Pi.smul_apply,Real.norm_eq_abs] using (y.2 i D g t).rum r
  · unfold tallB
    simpa only [mul_sum,mul_assoc] using
      mul_le_mul_of_nonneg_left (v o) (abs_nonneg r)

lemma regularEvenSub (P:BudgetPoint)(h a b:ℝ)(E F:RegBudget n)
    (u:EvenIncX Utrue E P h a)(v:EvenIncX Utrue F P h b):
    EvenIncX Utrue (E-F) P h (a+b):=by
  rw [sub_eq_add_neg]
  exact incEvenAdd u (by simpa only [neg_one_smul,abs_neg,abs_one,one_mul] using crestEven v (-1))

lemma packedEvenSub (P:BudgetPoint)(h z a b:ℝ)(E F:Cusp n)
    (u:PackedEven P h z E a)(v:PackedEven P h z F b):
    PackedEven P h z (E-F) (a+b):=by
  rw [sub_eq_add_neg]
  exact packedEvenAdd P h z a b E (-F) u
    (by simpa only [neg_one_smul,abs_neg,abs_one,one_mul] using packedEvenScale P h z b (-1) F v)

/-- Exact Cordial.economy algebra on the even master coordinates.
The input field and price are the actual selected fixture, not a
synthetic source. -/
lemma economyEven (P:BudgetPoint)(h z a b c d:ℝ)
    (E E0 LE:RegBudget n)(K K0 LA:Cusp n)
    (hE:E=E0+LE)(hK:K=K0+LA)
    (pE:EvenIncX Utrue E P h a)(p0:EvenIncX Utrue E0 P h b)
    (pK:PackedEven P h z K c)(pK0:Packed P h z K0 d)
    (gK:ZealQ K)(g0:ZealQ K0):
    EvenIncX Utrue LE P h (a+b) ∧ PackedEven P h z LA (c+d) ∧ ZealQ LA:=by
  have h0:LE=E-E0:=by rw [hE];abel
  have h1:LA=K-K0:=by rw [hK];abel
  rw [h0,h1]
  exact ⟨regularEvenSub P h a b E E0 pE p0,
    packedEvenSub P h z c d K K0 pK (packedEvenOfNeutral P h z d K0 pK0),
    Cash.zealSub gK g0⟩

/-- Actual real-linearity of complete noncash maps supplies their
correct positive scaled tariff after the genuine rescaled input
master receipts, not an assumed mixed-only real-price book. -/
lemma rationEven (P:BudgetPoint)(h z a b r:ℝ)
    (LE LE0:RegBudget n)(LA LA0:Cusp n)
    (hr:0<r)(hE:LE=r•LE0)(hA:LA=r•LA0)
    (pE:EvenIncX Utrue LE0 P h a)
    (pK:PackedEven P h z LA0 b)(g:ZealQ LA0):
    EvenIncX Utrue LE P h (r*a) ∧ PackedEven P h z LA (r*b) ∧ ZealQ LA:=by
  rw [hE,hA]
  refine ⟨by simpa [abs_of_pos hr] using crestEven pE r,
    by simpa [abs_of_pos hr] using packedEvenScale P h z b r LA0 pK,?_⟩
  intro s W t j D v u
  exact (congrArg (r • ·) (g s W t j D v u)).trans (map_smul ..).symm
end YM.CF.Py.Rate
