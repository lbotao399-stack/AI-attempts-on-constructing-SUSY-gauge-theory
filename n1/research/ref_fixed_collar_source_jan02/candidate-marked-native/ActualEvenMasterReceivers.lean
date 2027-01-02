import ActualEvenRealPromotion
import ActualEvenDeterministicAssembly
import ActualEvenContourJars
import YM.CF.Vp929.Pre.Stipple
set_option autoImplicit false
noncomputable section
namespace YM.CF.Py.Rate
open Function NormedSpace Filter Metric Lattice Wilson Finset RG Larch Vow Scree Ione Skye Salt Bake
open YM.CF.Larch.EvenSource YM.CF.Vow.EvenSource YM.CF.Scree.EvenSource
open YM.CF.Ione.EvenSource
open scoped BigOperators Classical
variable {n:Side} (P:BudgetPoint) (h:ℝ)

/-- Original Stipple.CostsPaid interface, retaining the actual even
    regular picture and all forced masks. -/
structure FullMasterEven (A:Cusp n)(E:RegBudget n)(K:Cusp n)
    (a HS LK X Y:ℝ) : Prop where
  emptyC : MonoEvenQ P h (P.supportExponent+1+1+1) (nixV A) HS
  mark : MarkedEven P h (P.supportExponent+1+1+1) A LK
  claim : DuesEven Utrue P h E X
  buys : PackedEven P h (P.supportExponent+1+1) K Y
  sell : PreREven P A E K a h Y X
  zeal : ZealQ K

/-- Use the actual full deterministic Trim receiver and the original
    stronger exponent of the separately supplied Marked price.
    The original weaker Trim mark exponent is NOT substituted. -/
lemma fullMasterOfTrim (A:Cusp n)(E:RegBudget n)(K:Cusp n)
    (a HS LK X Y:ℝ)(Bv:blazeK n)
    (T:TrimEven P (nixV A) A h Y LK X HS a E K)
    (hK:EvenArmsK P A Bv h)
    (hk:∀ o:Seat n,tallB (Vow.hymn Bv) P.B (P.supportExponent+1+1+1) o≤LK):
    FullMasterEven P h A E K a HS LK X Y:=by
  obtain ⟨C,v,C',u,w,p,s,zealK,_,_,_,_,claim,sell⟩:=T.render
  refine ⟨⟨C,w,fun o=>Sour.dutyK (P:=P) u o⟩,
    ⟨Bv,fun i D q=>hK.price i D (mem_filter.mp q).2.1 (mem_filter.mp q).2.2,hk⟩,
    claim,⟨v,p,s⟩,⟨claim,sell⟩,zealK⟩

/-- Exact common noncash correction cancellation at one original orbit.
    All three expressions are actual local Ciphers. -/
lemma promotedSell (B B' Z A A':Cipher n)
    (hMaster:B=A) (hBook:B+Z=A) (hZoom:B'+Z=A') : B'=A':=by
  have hz:Z=0:=add_left_cancel ((hBook.trans hMaster.symm).trans (add_zero B).symm)
  simpa [hz] using hZoom

/-- Full real difference promotion.  The three difference price
    hypotheses are YoungEven and differsEven for the SAME actual
    tiny/grand port.  The final equality is the exact common noncash
    receiver above, not a normalization comparison. -/
lemma fullMasterPromotion
    (A A':Cusp n)(E E':RegBudget n)(K K':Cusp n)
    (a a' HS LK X Y ds dm de dk:ℝ)
    (H:FullMasterEven P h A E K a HS LK X Y)
    (hA:MonoEvenQ P h (P.supportExponent+1+1+1) (nixV A'-nixV A) ds)
    (hM:MarkedEven P h (P.supportExponent+1+1+1) (A'-A) dm)
    (hE:EvenIncX Utrue (E'-E) P h de)
    (hK:PackedEven P h (P.supportExponent+1+1) (K'-K) dk)
    (hZ:ZealQ K')
    (hS:∀ V:Orbit n,FleetS P.threshold V.1→
       coldE P (FeeD P (nixV A')) V =
       owed_E n a' + exponentL P E' V.1 + fuelV P K' V):
    FullMasterEven P h A' E' K' a' (HS+ds) (LK+dm) (X+de) (Y+dk):=by
  have ee : E'=E+(E'-E):=by abel
  have ak : K'=K+(K'-K):=by abel
  have aa : A'=A+(A'-A):=by abel
  have fn : nixV A'=nixV A+(nixV A'-nixV A):=by abel
  have hInc : EvenIncX Utrue E' P h (X+de):=ee.symm ▸ (incEvenAdd H.claim hE)
  refine ⟨?_,?_,hInc,?_,⟨hInc,hS⟩,hZ⟩
  · rw [fn]; exact H.emptyC.add hA
  · rw [aa]; exact markedEvenAdd P h _ _ _ _ H.mark hM
  · rw [ak]; exact packedEvenAdd P h _ _ _ _ H.buys hK
end YM.CF.Py.Rate
