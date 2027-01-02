import ActualEvenPreamble
import ActualEvenDeterministicTrim
import ActualEvenAzure
import ActualEvenBankerReceipt
import YM.CF.Vp929.Pre.Stipple
set_option autoImplicit false
noncomputable section
namespace YM.CF.Py.Rate
open Function NormedSpace Filter Metric Lattice Wilson Finset RG Larch Vow Scree Ione Skye Salt Bake
open YM.CF.Larch.EvenSource YM.CF.Vow.EvenSource YM.CF.Scree.EvenSource
open scoped BigOperators Classical
variable {n:Side}
structure PreREven (P:BudgetPoint)(F:Cusp n)(E:RegBudget n)(K:Cusp n)
    (a H z v:ℝ):Prop where
  firm:EvenIncX Utrue E P H v
  sell (k:Orbit n):FleetS P.threshold k.1→
    coldE P (FeeD P (fun X=>F X ∅)) k=
      owed_E n a+exponentL P E k.1+fuelV P K k

/-- The common noncash terms cancel exactly from each complete
master-versus-zoomed source on the same physical chart. This proof
does not use Neutral on either actual bank or drop force. -/
lemma evenNoncashZero (P:BudgetPoint)(V:Orbit n)
    (Z A B C:Cipher n)
    (hMaster:A=B)(hBook:A+Z=B)(hZoom:C+Z=A):
    Z=0 ∧ C=A:=by
  have h:Z=0:=add_left_cancel (hBook.trans (hMaster.symm.trans (add_zero A).symm))
  exact ⟨h,by simpa [h] using hZoom⟩

lemma packedEvenOfNeutral (P:BudgetPoint)(h a b:ℝ)(K:Cusp n)
    (u:Packed P h a K b):PackedEven P h a K b:=by
  obtain ⟨x,y,z⟩:=u
  exact ⟨x,⟨y.1,fun i D p t=>EvenMedal.ofNeutral (y.2 i D p t)⟩,z⟩

lemma packedEvenAdd (P:BudgetPoint)(h a b c:ℝ)(K J:Cusp n)
    (u:PackedEven P h a K b)(v:PackedEven P h a J c):
    PackedEven P h a (K+J) (b+c):=by
  obtain ⟨x,y,t⟩:=u
  obtain ⟨x',y',t'⟩:=v
  refine ⟨x+x',anukEvenAdd y y',fun i=>?_⟩
  rw [tallEvenAdd]
  exact add_le_add (t i) (t' i)

lemma markedEvenAdd (P:BudgetPoint)(h a b c:ℝ)(K J:Cusp n)
    (u:MarkedEven P h a K b)(v:MarkedEven P h a J c):
    MarkedEven P h a (K+J) (b+c):=by
  obtain ⟨x,y,t⟩:=u
  obtain ⟨x',y',t'⟩:=v
  refine ⟨x+x',fun i D hd=>(y i D hd).plus (y' i D hd),fun i=>?_⟩
  have hY:Vow.hymn (x+x')=Vow.hymn x+Vow.hymn x':=by
    funext k
    unfold Vow.hymn
    simp [Pi.add_apply,sum_add_distrib]
  rw [hY,tallEvenAdd]
  exact add_le_add (t i) (t' i)
end YM.CF.Py.Rate
