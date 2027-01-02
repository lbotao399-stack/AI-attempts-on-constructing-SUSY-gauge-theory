import ActualOldNativeFirstPathShapes432
import ActualOldNativeFixedCountableCoeffMeasurable432
import ActualOldNativePhysicalPrimitiveCoeffMeasurable432
namespace Step17Source.Occupied.Marked
open ActualOldNativeFixedCountableShape432 MeasureTheory Matrix
noncomputable section
variable {Z I J K Read:Type}[MeasurableSpace Z]
variable {n m:ℕ}
variable {S0:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read}
variable {S:Z→ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read}
theorem actualOldNativeAFCoeffMeasurable432
    (hS:∀z,ActualOldNativeFixedCountableShape432 S0 (S z))
    (hSm:ActualOldNativeFixedCoeffMeasurable432 S0 S hS)(v w:ℂ):
    ActualOldNativeFixedCoeffMeasurable432 (actualOldNativeColorAF432 S0 v) (fun z=>actualOldNativeColorAF432 (S z) w)
      (fun z=>actualOldNativeAFShape432 (hS z) v w):=by
  have hm:=actualOldNativeFixedCoeffAdjMeasurable432 hS hSm
  intro i j p a b
  cases i with
  | inl q=>exact measurable_const
  | inr q=>
    change Measurable (fun z=> (Complex.exp (w/2) • (S z).adj.coeff q.val j ((hS z).adj.shape q.val j p)) a b)
    simp only [Matrix.smul_apply,smul_eq_mul]
    exact measurable_const.mul (hm q.val j p a b)
theorem actualOldNativeAGCoeffMeasurable432
    (hS:∀z,ActualOldNativeFixedCountableShape432 S0 (S z))
    (hSm:ActualOldNativeFixedCoeffMeasurable432 S0 S hS)(v w:ℂ):
    ActualOldNativeFixedCoeffMeasurable432 (actualOldNativeColorAG432 S0 v) (fun z=>actualOldNativeColorAG432 (S z) w)
      (fun z=>actualOldNativeAGShape432 (hS z) v w):=by
  intro i j p a b
  cases i with
  | inl q=>
    change Measurable (fun z=> (Complex.exp (w/2) • (S z).coeff q.val j ((hS z).shape q.val j p)) a b)
    simp only [Matrix.smul_apply,smul_eq_mul]
    exact measurable_const.mul (hSm q.val j p a b)
  | inr q=>exact measurable_const

end
end Step17Source.Occupied.Marked
namespace Step17Source.Occupied.Marked
open ActualOldNativeFixedCountableShape432 MeasureTheory Matrix
noncomputable section
variable {n m:ℕ}{Read Z:Type}[MeasurableSpace Z]
variable {S0:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read}
variable {S:Z→ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read}
variable {P0 B0:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read}
variable {P B:Z→ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read}
variable {H0:ActualCountableColorPath (ActualOldNativeSpinSite432 m) (ActualOldNativeSpinSite432 m) Read}
variable {H:Z→ActualCountableColorPath (ActualOldNativeSpinSite432 m) (ActualOldNativeSpinSite432 m) Read}
variable {A0:ActualCountableColorPath (ActualOldNativeSpinCompression432 n m) (ActualOldNativeSpinCompression432 n m) Read}
variable {A:Z→ActualCountableColorPath (ActualOldNativeSpinCompression432 n m) (ActualOldNativeSpinCompression432 n m) Read}
local instance : DecidableEq (ActualOldNativeSpinCompression432 n m) := Classical.decEq _
theorem actualOldNativeGramCoeffMeasurable432
    (hS:∀z,ActualOldNativeFixedCountableShape432 S0 (S z))
    (hP:∀z,ActualOldNativeFixedCountableShape432 P0 (P z))
    (hB:∀z,ActualOldNativeFixedCountableShape432 B0 (B z))
    (hH:∀z,ActualOldNativeFixedCountableShape432 H0 (H z))
    (hSm:ActualOldNativeFixedCoeffMeasurable432 S0 S hS)
    (hPm:ActualOldNativeFixedCoeffMeasurable432 P0 P hP)
    (hBm:ActualOldNativeFixedCoeffMeasurable432 B0 B hB)
    (hHm:ActualOldNativeFixedCoeffMeasurable432 H0 H hH)(v w:ℂ):
    ActualOldNativeFixedCoeffMeasurable432 (actualOldNativeColorGram432 S0 P0 B0 H0 v)
      (fun z=>actualOldNativeColorGram432 (S z) (P z) (B z) (H z) w)
      (fun z=>actualOldNativeGramShape432 (hS z) (hP z) (hB z) (hH z) v w):=by
  unfold actualOldNativeColorGram432 actualOldNativeGramShape432
  dsimp only
  apply actualOldNativeFixedCoeffAddMeasurable432
  · apply actualOldNativeFixedCoeffMulMeasurable432
    · apply actualOldNativeFixedCoeffMulMeasurable432
      · exact actualOldNativeFixedCoeffMulMeasurable432 _ _ (actualOldNativeAFCoeffMeasurable432 hS hSm v w) hBm
      · exact hPm
    · exact actualOldNativeFixedCoeffAdjMeasurable432 _
        (actualOldNativeFixedCoeffMulMeasurable432 _ _ (actualOldNativeAFCoeffMeasurable432 hS hSm (star v) (star w)) hBm)
  · apply actualOldNativeFixedCoeffMulMeasurable432
    · apply actualOldNativeFixedCoeffMulMeasurable432
      · exact actualOldNativeAGCoeffMeasurable432 hS hSm v w
      · exact actualOldNativeFixedCoeffAddMeasurable432 _ _ (actualOldNativeFixedCoeffConstMeasurable432 _)
          (actualOldNativeFixedCoeffScaleMeasurable432 hH hHm (-1) (-1))
    · exact actualOldNativeFixedCoeffAdjMeasurable432 _ (actualOldNativeAGCoeffMeasurable432 hS hSm (star v) (star w))

theorem actualOldNativeCompressionProductCoeffMeasurable432
    (hS:∀z,ActualOldNativeFixedCountableShape432 S0 (S z))
    (hP:∀z,ActualOldNativeFixedCountableShape432 P0 (P z))
    (hB:∀z,ActualOldNativeFixedCountableShape432 B0 (B z))
    (hH:∀z,ActualOldNativeFixedCountableShape432 H0 (H z))
    (hA:∀z,ActualOldNativeFixedCountableShape432 A0 (A z))
    (hSm:ActualOldNativeFixedCoeffMeasurable432 S0 S hS)
    (hPm:ActualOldNativeFixedCoeffMeasurable432 P0 P hP)
    (hBm:ActualOldNativeFixedCoeffMeasurable432 B0 B hB)
    (hHm:ActualOldNativeFixedCoeffMeasurable432 H0 H hH)
    (hAm:ActualOldNativeFixedCoeffMeasurable432 A0 A hA)(v w ζ ξ:ℂ):
    ActualOldNativeFixedCoeffMeasurable432 (actualOldNativeCompressionProduct432 S0 P0 B0 H0 v ζ A0)
      (fun z=>actualOldNativeCompressionProduct432 (S z) (P z) (B z) (H z) w ξ (A z))
      (fun z=>actualOldNativeCompressionProductShape432 (hS z) (hP z) (hB z) (hH z) (hA z) v w ζ ξ):=by
  unfold actualOldNativeCompressionProduct432 actualOldNativeCompressionProductShape432
  exact actualOldNativeFixedCoeffMulMeasurable432 _ _
    (actualOldNativeFixedCoeffAddMeasurable432 _ _
      (actualOldNativeGramCoeffMeasurable432 hS hP hB hH hSm hPm hBm hHm v w)
      (actualOldNativeFixedCoeffScaleMeasurable432 _ (actualOldNativeFixedCoeffConstMeasurable432 _) (-ζ) (-ξ))) hAm
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCompressionProductCoeffMeasurable432

namespace Step17Source.Occupied.Marked
open ActualOldNativeFixedCountableShape432
noncomputable section
variable {I J K Read:Type}
def ActualOldNativeShapeComp432 {A B C:ActualCountableColorPath I J Read}
    (hAB:ActualOldNativeFixedCountableShape432 A B)(hBC:ActualOldNativeFixedCountableShape432 B C)
    (hAC:ActualOldNativeFixedCountableShape432 A C):Prop:=
  ∀i j p,hBC.shape i j (hAB.shape i j p)=hAC.shape i j p
theorem actualOldNativeShapeCompRefl432(A:ActualCountableColorPath I J Read):
    ActualOldNativeShapeComp432 (refl A) (refl A) (refl A):=fun _ _ _=>rfl
theorem actualOldNativeShapeCompMul432
    {A B C:ActualCountableColorPath I J Read}{D E F:ActualCountableColorPath J K Read}
    {hAB:ActualOldNativeFixedCountableShape432 A B}{hBC:ActualOldNativeFixedCountableShape432 B C}
    {hAC:ActualOldNativeFixedCountableShape432 A C}
    {hDE:ActualOldNativeFixedCountableShape432 D E}{hEF:ActualOldNativeFixedCountableShape432 E F}
    {hDF:ActualOldNativeFixedCountableShape432 D F}
    (h₁:ActualOldNativeShapeComp432 hAB hBC hAC)(h₂:ActualOldNativeShapeComp432 hDE hEF hDF):
    ActualOldNativeShapeComp432 (hAB.mul hDE) (hBC.mul hEF) (hAC.mul hDF):=by
  intro i k p
  change (⟨p.1,(hBC.shape i p.1 (hAB.shape i p.1 p.2.1),hEF.shape p.1 k (hDE.shape p.1 k p.2.2))⟩:
      (C.mul F).Path i k)=⟨p.1,(hAC.shape i p.1 p.2.1,hDF.shape p.1 k p.2.2)⟩
  rw [h₁,h₂]
theorem actualOldNativeShapeCompAdd432
    {A B C D E F:ActualCountableColorPath I J Read}
    {hAB:ActualOldNativeFixedCountableShape432 A B}{hBC:ActualOldNativeFixedCountableShape432 B C}
    {hAC:ActualOldNativeFixedCountableShape432 A C}
    {hDE:ActualOldNativeFixedCountableShape432 D E}{hEF:ActualOldNativeFixedCountableShape432 E F}
    {hDF:ActualOldNativeFixedCountableShape432 D F}
    (h₁:ActualOldNativeShapeComp432 hAB hBC hAC)(h₂:ActualOldNativeShapeComp432 hDE hEF hDF):
    ActualOldNativeShapeComp432 (hAB.add hDE) (hBC.add hEF) (hAC.add hDF):=by
  intro i j p
  cases p with
  | inl p=>exact congrArg Sum.inl (h₁ i j p)
  | inr p=>exact congrArg Sum.inr (h₂ i j p)
theorem actualOldNativeShapeCompScale432
    {A B C:ActualCountableColorPath I J Read}
    {hAB:ActualOldNativeFixedCountableShape432 A B}{hBC:ActualOldNativeFixedCountableShape432 B C}
    {hAC:ActualOldNativeFixedCountableShape432 A C}(x y z:ℂ)
    (h:ActualOldNativeShapeComp432 hAB hBC hAC):
    ActualOldNativeShapeComp432 (hAB.scale x y) (hBC.scale y z) (hAC.scale x z):=h
theorem actualOldNativeShapeCompAdj432
    {A B C:ActualCountableColorPath I J Read}
    {hAB:ActualOldNativeFixedCountableShape432 A B}{hBC:ActualOldNativeFixedCountableShape432 B C}
    {hAC:ActualOldNativeFixedCountableShape432 A C}
    (h:ActualOldNativeShapeComp432 hAB hBC hAC):
    ActualOldNativeShapeComp432 hAB.adj hBC.adj hAC.adj:=fun j i p=>h i j p
theorem actualOldNativeShapeCompPow432 [DecidableEq I]
    {A B C:ActualCountableColorPath I I Read}
    {hAB:ActualOldNativeFixedCountableShape432 A B}{hBC:ActualOldNativeFixedCountableShape432 B C}
    {hAC:ActualOldNativeFixedCountableShape432 A C}
    (h:ActualOldNativeShapeComp432 hAB hBC hAC)(k:ℕ):
    ActualOldNativeShapeComp432 (hAB.pow k) (hBC.pow k) (hAC.pow k):=by
  induction k with
  | zero=>exact actualOldNativeShapeCompRefl432 _
  | succ k ih=>exact actualOldNativeShapeCompMul432 h ih
theorem actualOldNativeShapeCompSeries432
    {A B C:ℕ→ActualCountableColorPath I J Read}
    {hAB:∀k,ActualOldNativeFixedCountableShape432 (A k) (B k)}
    {hBC:∀k,ActualOldNativeFixedCountableShape432 (B k) (C k)}
    {hAC:∀k,ActualOldNativeFixedCountableShape432 (A k) (C k)}
    (x y z:ℕ→ℂ)(h:∀k,ActualOldNativeShapeComp432 (hAB k) (hBC k) (hAC k)):
    ActualOldNativeShapeComp432 (series x y hAB) (series y z hBC) (series x z hAC):=by
  intro i j p
  change (⟨p.1,(hBC p.1).shape i j ((hAB p.1).shape i j p.2)⟩:(ActualCountableColorPath.series z C).Path i j)=
    ⟨p.1,(hAC p.1).shape i j p.2⟩
  rw [h p.1]
theorem actualOldNativeShapeCompConditional432(p:Prop)[dec:Decidable p]
    {A B C D E F:ActualCountableColorPath I J Read}
    {hAB:ActualOldNativeFixedCountableShape432 A B}{hBC:ActualOldNativeFixedCountableShape432 B C}
    {hAC:ActualOldNativeFixedCountableShape432 A C}
    {hDE:ActualOldNativeFixedCountableShape432 D E}{hEF:ActualOldNativeFixedCountableShape432 E F}
    {hDF:ActualOldNativeFixedCountableShape432 D F}
    (h₁:ActualOldNativeShapeComp432 hAB hBC hAC)(h₂:ActualOldNativeShapeComp432 hDE hEF hDF):
    ActualOldNativeShapeComp432 (actualOldNativeConditionalShape432 p hAB hDE)
      (actualOldNativeConditionalShape432 p hBC hEF) (actualOldNativeConditionalShape432 p hAC hDF):=by
  by_cases hp:p
  · have he:p=True:=propext (iff_true_intro hp)
    subst p
    have hd:dec=isTrue True.intro:=Subsingleton.elim _ _
    subst dec
    exact h₁
  · have he:p=False:=propext (iff_false_intro hp)
    subst p
    have hd:dec=isFalse (fun h=>h):=Subsingleton.elim _ _
    subst dec
    exact h₂
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeShapeCompMul432
#print axioms Step17Source.Occupied.Marked.actualOldNativeShapeCompConditional432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeCanonicalLiftPath851 ActualOldNativeFixedCountableShape432
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
local instance : DecidableEq (ActualOldNativeSpinCompression432 n m) := Classical.decEq _
theorem actualOldNativeBareBlockShapeComp432(A B C:Op n)(rad:ℕ)(rm:Link n→List Read)(stride:ℕ)(a:ℝ):
    ActualOldNativeShapeComp432 (actualOldNativeBareBlockShape432 A B rad rm stride a)
      (actualOldNativeBareBlockShape432 B C rad rm stride a)
      (actualOldNativeBareBlockShape432 A C rad rm stride a):=fun _ _ _=>rfl
theorem actualOldNativeBareProjectionShapeComp432(cut:NativeSite n)(U V W:Config n)
    (rm:Link n→List Read)(stride:ℕ)(a:ℝ):
    ActualOldNativeShapeComp432 (actualOldNativeBareProjectionShape432 cut U V rm stride a)
      (actualOldNativeBareProjectionShape432 cut V W rm stride a)
      (actualOldNativeBareProjectionShape432 cut U W rm stride a):=by
  unfold actualOldNativeBareProjectionShape432
  dsimp only
  apply actualOldNativeShapeCompScale432
  apply actualOldNativeShapeCompAdd432
  · exact actualOldNativeShapeCompRefl432 _
  · apply actualOldNativeShapeCompScale432
    apply actualOldNativeShapeCompMul432
    · exact actualOldNativeBareBlockShapeComp432 _ _ _ _ _ _ _
    · apply actualOldNativeShapeCompSeries432
      intro j
      apply actualOldNativeShapeCompSeries432
      intro r
      apply actualOldNativeShapeCompConditional432
      · apply actualOldNativeShapeCompMul432
        · exact actualOldNativeShapeCompPow432 (actualOldNativeBareBlockShapeComp432 _ _ _ _ _ _ _) j
        · exact actualOldNativeShapeCompPow432 (actualOldNativeBareBlockShapeComp432 _ _ _ _ _ _ _) r
      · exact actualOldNativeShapeCompRefl432 _
theorem actualOldNativeSmoothColumnShapeComp432(L:ℕ)(hL:0<L)(hn:n=L*m)(U V W:Config n)
    (cut:NativeSite n)(rm:Link n→List Read)(a:ℝ):
    ActualOldNativeShapeComp432 (actualOldNativeSmoothColumnShape432 L hL hn U V cut rm a)
      (actualOldNativeSmoothColumnShape432 L hL hn V W cut rm a)
      (actualOldNativeSmoothColumnShape432 L hL hn U W cut rm a):=fun _ _ _=>rfl
theorem actualOldNativeBandProjectionShapeComp432(F G H:LiftVector→Fin 4→Fin 4→ℂ)(U V W:Config n)
    (cut:NativeSite n)(η K:ℝ)(rm:Link n→List Read)(stride:ℕ)(a:ℝ):
    ActualOldNativeShapeComp432 (actualOldNativeBandProjectionShape432 F G U V cut η K rm stride a)
      (actualOldNativeBandProjectionShape432 G H V W cut η K rm stride a)
      (actualOldNativeBandProjectionShape432 F H U W cut η K rm stride a):=by
  unfold actualOldNativeBandProjectionShape432
  apply actualOldNativeShapeCompScale432
  apply actualOldNativeShapeCompAdd432
  · exact actualOldNativeShapeCompRefl432 _
  · apply actualOldNativeShapeCompMul432
    · exact fun _ _ _=>rfl
    · apply actualOldNativeShapeCompSeries432
      intro k
      exact actualOldNativeShapeCompPow432 (fun _ _ _=>rfl) k
theorem actualOldNativeCorrectorShapeComp432(W L:ℕ)(hW:0<W)(hL:0<L)(hn:n=L*m)
    (ζ ξ ω:ℂ)(U V X:Config n)(cut:NativeSite n)(rm:Link n→List Read)(a:ℝ):
    ActualOldNativeShapeComp432 (actualOldNativeCorrectorShape432 W L hW hL hn ζ ξ U V cut rm a)
      (actualOldNativeCorrectorShape432 W L hW hL hn ξ ω V X cut rm a)
      (actualOldNativeCorrectorShape432 W L hW hL hn ζ ω U X cut rm a):=fun _ _ _=>rfl

variable {S T U:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read}
variable {hST:ActualOldNativeFixedCountableShape432 S T}{hTU:ActualOldNativeFixedCountableShape432 T U}
variable {hSU:ActualOldNativeFixedCountableShape432 S U}
theorem actualOldNativeAFShapeComp432(v w z:ℂ)(h:ActualOldNativeShapeComp432 hST hTU hSU):
    ActualOldNativeShapeComp432 (actualOldNativeAFShape432 hST v w) (actualOldNativeAFShape432 hTU w z)
      (actualOldNativeAFShape432 hSU v z):=by
  intro i j p
  cases i with
  | inl i=>rfl
  | inr i=>exact h j i.val p
theorem actualOldNativeAGShapeComp432(v w z:ℂ)(h:ActualOldNativeShapeComp432 hST hTU hSU):
    ActualOldNativeShapeComp432 (actualOldNativeAGShape432 hST v w) (actualOldNativeAGShape432 hTU w z)
      (actualOldNativeAGShape432 hSU v z):=by
  intro i j p
  cases i with
  | inl i=>exact h i.val j p
  | inr i=>rfl
variable {P Q R B C D:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read}
variable {H I' J':ActualCountableColorPath (ActualOldNativeSpinSite432 m) (ActualOldNativeSpinSite432 m) Read}
variable {hPQ:ActualOldNativeFixedCountableShape432 P Q}{hQR:ActualOldNativeFixedCountableShape432 Q R}
variable {hPR:ActualOldNativeFixedCountableShape432 P R}
variable {hBC:ActualOldNativeFixedCountableShape432 B C}{hCD:ActualOldNativeFixedCountableShape432 C D}
variable {hBD:ActualOldNativeFixedCountableShape432 B D}
variable {hHI:ActualOldNativeFixedCountableShape432 H I'}{hIJ:ActualOldNativeFixedCountableShape432 I' J'}
variable {hHJ:ActualOldNativeFixedCountableShape432 H J'}
theorem actualOldNativeGramShapeComp432(v w z:ℂ)
    (hS:ActualOldNativeShapeComp432 hST hTU hSU)
    (hP:ActualOldNativeShapeComp432 hPQ hQR hPR)
    (hB:ActualOldNativeShapeComp432 hBC hCD hBD)
    (hH:ActualOldNativeShapeComp432 hHI hIJ hHJ):
    ActualOldNativeShapeComp432 (actualOldNativeGramShape432 hST hPQ hBC hHI v w)
      (actualOldNativeGramShape432 hTU hQR hCD hIJ w z)
      (actualOldNativeGramShape432 hSU hPR hBD hHJ v z):=by
  unfold actualOldNativeGramShape432
  dsimp only
  exact actualOldNativeShapeCompAdd432
    (actualOldNativeShapeCompMul432
      (actualOldNativeShapeCompMul432 (actualOldNativeShapeCompMul432 (actualOldNativeAFShapeComp432 _ _ _ hS) hB) hP)
      (actualOldNativeShapeCompAdj432 (actualOldNativeShapeCompMul432 (actualOldNativeAFShapeComp432 _ _ _ hS) hB)))
    (actualOldNativeShapeCompMul432
      (actualOldNativeShapeCompMul432 (actualOldNativeAGShapeComp432 _ _ _ hS)
        (actualOldNativeShapeCompAdd432 (actualOldNativeShapeCompRefl432 _) (actualOldNativeShapeCompScale432 _ _ _ hH)))
      (actualOldNativeShapeCompAdj432 (actualOldNativeAGShapeComp432 _ _ _ hS)))
variable {A0 A1 A2:ActualCountableColorPath (ActualOldNativeSpinCompression432 n m) (ActualOldNativeSpinCompression432 n m) Read}
variable {hA01:ActualOldNativeFixedCountableShape432 A0 A1}{hA12:ActualOldNativeFixedCountableShape432 A1 A2}
variable {hA02:ActualOldNativeFixedCountableShape432 A0 A2}
theorem actualOldNativeCompressionProductShapeComp432(v w z ζ ξ ω:ℂ)
    (hS:ActualOldNativeShapeComp432 hST hTU hSU)
    (hP:ActualOldNativeShapeComp432 hPQ hQR hPR)
    (hB:ActualOldNativeShapeComp432 hBC hCD hBD)
    (hH:ActualOldNativeShapeComp432 hHI hIJ hHJ)
    (hA:ActualOldNativeShapeComp432 hA01 hA12 hA02):
    ActualOldNativeShapeComp432 (actualOldNativeCompressionProductShape432 hST hPQ hBC hHI hA01 v w ζ ξ)
      (actualOldNativeCompressionProductShape432 hTU hQR hCD hIJ hA12 w z ξ ω)
      (actualOldNativeCompressionProductShape432 hSU hPR hBD hHJ hA02 v z ζ ω):=by
  unfold actualOldNativeCompressionProductShape432
  exact actualOldNativeShapeCompMul432 (actualOldNativeShapeCompAdd432
    (actualOldNativeGramShapeComp432 v w z hS hP hB hH)
    (actualOldNativeShapeCompScale432 _ _ _ (actualOldNativeShapeCompRefl432 _))) hA
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBareProjectionShapeComp432
#print axioms Step17Source.Occupied.Marked.actualOldNativeBandProjectionShapeComp432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCompressionProductShapeComp432

namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeGroupedPathPrice851 ActualOldNativeFixedCountableShape432 MeasureTheory Matrix
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]{Read Z:Type}[MeasurableSpace Z]
local instance : DecidableEq (ActualOldNativeSpinCompression432 n m) := Classical.decEq _
variable (L:ℕ)(hL:0<L)(hn:n=L*m)(cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)
variable (readX readF:Link n→List Read)(readC:Link m→List Read)
def actualOldNativeFirstPhysicalProduct432(U V:Config n)(W:Config m)(z ζ:ℂ):
    ActualCountableColorPath (ActualOldNativeSpinCompression432 n m) (ActualOldNativeSpinCompression432 n m) Read:=
  actualOldNativeCompressionProduct432 (actualOldNativeSmoothColorColumn432 L hL hn U cutF readX a)
    (actualOldNativeBareInitialCutColorProjectionBank432 cutF V readF 1 a) ActualCountableColorPath.one
    (actualOldNativeFirstSmoothBandProjection432 L hL W cutC η K readC a) z ζ
    (actualOldNativeCompressionCorrector432 1 L (by decide) hL hn ζ U cutF readX a)
def actualOldNativeFirstPhysicalProductShape432(U V:Config n)(W:Config m)(U' V':Config n)(W':Config m)(z w ζ ξ:ℂ):
    ActualOldNativeFixedCountableShape432 (actualOldNativeFirstPhysicalProduct432 L hL hn cutF cutC η K a readX readF readC U V W z ζ)
      (actualOldNativeFirstPhysicalProduct432 L hL hn cutF cutC η K a readX readF readC U' V' W' w ξ):=
  actualOldNativeCompressionProductShape432 (actualOldNativeSmoothColumnShape432 L hL hn U U' cutF readX a)
    (actualOldNativeBareProjectionShape432 cutF V V' readF 1 a)
    (refl (ActualCountableColorPath.one : ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read))
    (actualOldNativeBandProjectionShape432 (actualOldNativeOccupiedSpinFourier432 L hL .smooth)
      (actualOldNativeOccupiedSpinFourier432 L hL .smooth) W W' cutC η K readC L a)
    (actualOldNativeCorrectorShape432 1 L (by decide) hL hn ζ ξ U U' cutF readX a) z w ζ ξ

theorem actualOldNativeFirstPhysicalProductCoeffMeasurable432
    (U0 V0:Config n)(W0:Config m)(U V:Z→Config n)(W:Z→Config m)
    (hU:Measurable U)(hV:Measurable V)(hW:Measurable W)(z w ζ ξ:ℂ):
    ActualOldNativeFixedCoeffMeasurable432
      (actualOldNativeFirstPhysicalProduct432 L hL hn cutF cutC η K a readX readF readC U0 V0 W0 z ζ)
      (fun t=>actualOldNativeFirstPhysicalProduct432 L hL hn cutF cutC η K a readX readF readC (U t) (V t) (W t) w ξ)
      (fun t=>actualOldNativeFirstPhysicalProductShape432 L hL hn cutF cutC η K a readX readF readC U0 V0 W0 (U t) (V t) (W t) z w ζ ξ):=
  actualOldNativeCompressionProductCoeffMeasurable432 _ _ _ _ _
    (actualOldNativeSmoothColumnCoeffMeasurable432 L hL hn U0 U hU cutF readX a)
    (actualOldNativeBareProjectionCoeffMeasurable432 V0 V hV cutF readF 1 a)
    (actualOldNativeFixedCoeffConstMeasurable432 _)
    (actualOldNativeBandProjectionCoeffMeasurable432 _ _ W0 W hW cutC η K readC L a)
    (actualOldNativeCorrectorCoeffMeasurable432 1 L (by decide) hL hn ζ ξ U0 U hU cutF readX a) z w ζ ξ

theorem actualOldNativeFirstPhysicalProductShapeComp432
    (U0 V0:Config n)(W0:Config m)(U1 V1:Config n)(W1:Config m)
    (U2 V2:Config n)(W2:Config m)(v w z ζ ξ ω:ℂ):
    ActualOldNativeShapeComp432
      (actualOldNativeFirstPhysicalProductShape432 L hL hn cutF cutC η K a readX readF readC U0 V0 W0 U1 V1 W1 v w ζ ξ)
      (actualOldNativeFirstPhysicalProductShape432 L hL hn cutF cutC η K a readX readF readC U1 V1 W1 U2 V2 W2 w z ξ ω)
      (actualOldNativeFirstPhysicalProductShape432 L hL hn cutF cutC η K a readX readF readC U0 V0 W0 U2 V2 W2 v z ζ ω):=
  actualOldNativeCompressionProductShapeComp432 v w z ζ ξ ω
    (actualOldNativeSmoothColumnShapeComp432 L hL hn U0 U1 U2 cutF readX a)
    (actualOldNativeBareProjectionShapeComp432 cutF V0 V1 V2 readF 1 a)
    (actualOldNativeShapeCompRefl432 _)
    (actualOldNativeBandProjectionShapeComp432 _ _ _ W0 W1 W2 cutC η K readC L a)
    (actualOldNativeCorrectorShapeComp432 1 L (by decide) hL hn ζ ξ ω U0 U1 U2 cutF readX a)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstPhysicalProductCoeffMeasurable432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstPhysicalProductShapeComp432

namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualNativeSignedPathStokes948 ActualOldNativeFixedCountableShape432 MeasureTheory Matrix
noncomputable section
set_option maxHeartbeats 1800000
variable {n m:ℕ}[NeZero n][NeZero m]{Read Z:Type}[MeasurableSpace Z]
local instance : DecidableEq (ActualOldNativeSpinCompression432 n m) := Classical.decEq _
def actualOldNativeCompressionResidualShape432
    {A B:ActualOldNativeCompressionRawFlatPaths432 (ActualOldNativeSpinCompression432 n m) Read}
    (hRaw:ActualOldNativeFixedCountableShape432 A.raw B.raw)
    (L:ℕ)(hL:0<L)(hn:n=L*m)(U V:Config n)(readMap:Link n→List Read)(a:ℝ):
    ActualOldNativeFixedCountableShape432 (actualOldNativeCompressionGroupedResidual432 A L hL hn U readMap a)
      (actualOldNativeCompressionGroupedResidual432 B L hL hn V readMap a) where
  shape:=hRaw.shape
  sameLift:=hRaw.sameLift
  sameReads i j p:=by
    change A.raw.reads i j p++(actualRouteReads _ (canonicalRoute (A.raw.lift i j p))).flatMap readMap=
      B.raw.reads i j (hRaw.shape i j p)++(actualRouteReads _ (canonicalRoute (B.raw.lift i j (hRaw.shape i j p)))).flatMap readMap
    rw [hRaw.sameReads,hRaw.sameLift]
  sameWeight i j p:=by
    change A.raw.weight i j p*Real.exp (a*(canonicalRoute (A.raw.lift i j p)).length)=
      B.raw.weight i j (hRaw.shape i j p)*Real.exp (a*(canonicalRoute (B.raw.lift i j (hRaw.shape i j p))).length)
    rw [hRaw.sameWeight,hRaw.sameLift]


def actualOldNativeCompressionRawFlatFromShape432 {I R:Type}
    {A B:ActualCountableColorPath I I R}(h:ActualOldNativeFixedCountableShape432 A B):
    ActualOldNativeCompressionRawFlatPaths432 I R:=
  ⟨A,B,h.shape,h.sameLift⟩
theorem actualOldNativeGroupedResidualCoeffMeasurable432
    {A B:ActualCountableColorPath (ActualOldNativeSpinCompression432 n m) (ActualOldNativeSpinCompression432 n m) Read}
    {C:Z→ActualCountableColorPath (ActualOldNativeSpinCompression432 n m) (ActualOldNativeSpinCompression432 n m) Read}
    (hRaw:∀z,ActualOldNativeFixedCountableShape432 A (C z))
    (hA:ActualOldNativeFixedCoeffMeasurable432 A C hRaw)
    (hFlat:ActualOldNativeFixedCountableShape432 A B)
    (hCF:∀z,ActualOldNativeFixedCountableShape432 (C z) B)
    (hc:∀z,ActualOldNativeShapeComp432 (hRaw z) (hCF z) hFlat)
    (L:ℕ)(hL:0<L)(hn:n=L*m)(U0:Config n)(U:Z→Config n)(hU:Measurable U)
    (rm:Link n→List Read)(a:ℝ):
    ActualOldNativeFixedCoeffMeasurable432
      (actualOldNativeCompressionGroupedResidual432 (actualOldNativeCompressionRawFlatFromShape432 hFlat) L hL hn U0 rm a)
      (fun z=>actualOldNativeCompressionGroupedResidual432 (actualOldNativeCompressionRawFlatFromShape432 (hCF z)) L hL hn (U z) rm a)
      (fun z=>actualOldNativeCompressionResidualShape432 (hRaw z) L hL hn U0 (U z) rm a):=by
  intro i j p c d
  change Measurable (fun z=>(B.coeff i j ((hCF z).shape i j ((hRaw z).shape i j p))*
    actualOldNativeAdjointBlock432 (signedTransport (U z) (actualOldNativeCompressionFineSite432 L hL hn i)
      (canonicalRoute ((C z).lift i j ((hRaw z).shape i j p))))-
    (C z).coeff i j ((hRaw z).shape i j p)) c d)
  have he:∀z,(hCF z).shape i j ((hRaw z).shape i j p)=hFlat.shape i j p:=fun z=>hc z i j p
  simp_rw [he,← (hRaw _).sameLift i j p,Matrix.sub_apply,Matrix.mul_apply]
  exact (Finset.measurable_fun_sum _ (fun k _=>measurable_const.mul
    (actualOldNativeAdjointPathEntryMeasurable432 U hU _ _ k d))).sub (hA i j p c d)

variable (L:ℕ)(hL:0<L)(hn:n=L*m)(cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)
variable (readX readF:Link n→List Read)(readC:Link m→List Read)
def actualOldNativeFirstPhysicalResidual432(U V:Config n)(W:Config m)(z ζ:ℂ):
    ActualCountableColorPath (ActualOldNativeSpinCompression432 n m) (ActualOldNativeSpinCompression432 n m) Read:=
  actualOldNativeCompressionGroupedResidual432
    (actualOldNativeCompressionRawFlatFromShape432
      (actualOldNativeFirstPhysicalProductShape432 L hL hn cutF cutC η K a readX readF readC U V W (fun _=>1) (fun _=>1) (fun _=>1) z 0 ζ ζ))
    L hL hn U readX a
def actualOldNativeFirstPhysicalResidualShape432(U V:Config n)(W:Config m)(U' V':Config n)(W':Config m)(z w ζ ξ:ℂ):
    ActualOldNativeFixedCountableShape432
      (actualOldNativeFirstPhysicalResidual432 L hL hn cutF cutC η K a readX readF readC U V W z ζ)
      (actualOldNativeFirstPhysicalResidual432 L hL hn cutF cutC η K a readX readF readC U' V' W' w ξ):=
  actualOldNativeCompressionResidualShape432
    (actualOldNativeFirstPhysicalProductShape432 L hL hn cutF cutC η K a readX readF readC U V W U' V' W' z w ζ ξ) L hL hn U U' readX a

theorem actualOldNativeFirstPhysicalResidualCoeffMeasurable432
    (U0 V0:Config n)(W0:Config m)(U V:Z→Config n)(W:Z→Config m)
    (hU:Measurable U)(hV:Measurable V)(hW:Measurable W)(z w ζ:ℂ):
    ActualOldNativeFixedCoeffMeasurable432
      (actualOldNativeFirstPhysicalResidual432 L hL hn cutF cutC η K a readX readF readC U0 V0 W0 z ζ)
      (fun t=>actualOldNativeFirstPhysicalResidual432 L hL hn cutF cutC η K a readX readF readC (U t) (V t) (W t) w ζ)
      (fun t=>actualOldNativeFirstPhysicalResidualShape432 L hL hn cutF cutC η K a readX readF readC U0 V0 W0 (U t) (V t) (W t) z w ζ ζ):=
  actualOldNativeGroupedResidualCoeffMeasurable432 _
    (actualOldNativeFirstPhysicalProductCoeffMeasurable432 L hL hn cutF cutC η K a readX readF readC U0 V0 W0 U V W hU hV hW z w ζ ζ)
    _ _ (fun t=>actualOldNativeFirstPhysicalProductShapeComp432 L hL hn cutF cutC η K a readX readF readC U0 V0 W0 (U t) (V t) (W t) (fun _=>1) (fun _=>1) (fun _=>1) z w 0 ζ ζ ζ)
    L hL hn U0 U hU readX a

def actualOldNativeFirstPhysicalResolvent432(U V:Config n)(W:Config m)(z ζ:ℂ):
    ActualCountableColorPath (ActualOldNativeSpinCompression432 n m) (ActualOldNativeSpinCompression432 n m) Read:=
  actualOldNativeCompressionCountableInverse432 (actualOldNativeCompressionCorrector432 1 L (by decide) hL hn ζ U cutF readX a)
    (actualOldNativeFirstPhysicalResidual432 L hL hn cutF cutC η K a readX readF readC U V W z ζ)
def actualOldNativeFirstPhysicalResolventShape432(U V:Config n)(W:Config m)(U' V':Config n)(W':Config m)(z w ζ ξ:ℂ):
    ActualOldNativeFixedCountableShape432
      (actualOldNativeFirstPhysicalResolvent432 L hL hn cutF cutC η K a readX readF readC U V W z ζ)
      (actualOldNativeFirstPhysicalResolvent432 L hL hn cutF cutC η K a readX readF readC U' V' W' w ξ):=
  mul (actualOldNativeCorrectorShape432 1 L (by decide) hL hn ζ ξ U U' cutF readX a)
    (series _ _ (fun k=>pow (actualOldNativeFirstPhysicalResidualShape432 L hL hn cutF cutC η K a readX readF readC U V W U' V' W' z w ζ ξ) k))
theorem actualOldNativeFirstPhysicalResolventCoeffMeasurable432
    (U0 V0:Config n)(W0:Config m)(U V:Z→Config n)(W:Z→Config m)
    (hU:Measurable U)(hV:Measurable V)(hW:Measurable W)(z w ζ:ℂ):
    ActualOldNativeFixedCoeffMeasurable432
      (actualOldNativeFirstPhysicalResolvent432 L hL hn cutF cutC η K a readX readF readC U0 V0 W0 z ζ)
      (fun t=>actualOldNativeFirstPhysicalResolvent432 L hL hn cutF cutC η K a readX readF readC (U t) (V t) (W t) w ζ)
      (fun t=>actualOldNativeFirstPhysicalResolventShape432 L hL hn cutF cutC η K a readX readF readC U0 V0 W0 (U t) (V t) (W t) z w ζ ζ):=by
  unfold actualOldNativeFirstPhysicalResolvent432 actualOldNativeFirstPhysicalResolventShape432 actualOldNativeCompressionCountableInverse432
  apply actualOldNativeFixedCoeffMulMeasurable432
  · exact actualOldNativeCorrectorCoeffMeasurable432 1 L (by decide) hL hn ζ ζ U0 U hU cutF readX a
  · apply actualOldNativeFixedCoeffSeriesMeasurable432
    intro k
    exact actualOldNativeFixedCoeffPowMeasurable432 _
      (actualOldNativeFirstPhysicalResidualCoeffMeasurable432 L hL hn cutF cutC η K a readX readF readC U0 V0 W0 U V W hU hV hW z w ζ) k
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstPhysicalResidualCoeffMeasurable432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstPhysicalResolventCoeffMeasurable432

namespace Step17Source.Occupied.Marked
open ActualOldNativeFixedCountableShape432
noncomputable section
variable {n m:ℕ}{Read:Type}
def actualOldNativeRowsShape432{I J K:Type}{A B:ActualCountableColorPath I K Read}
    {C D:ActualCountableColorPath J K Read}
    (hA:ActualOldNativeFixedCountableShape432 A B)(hC:ActualOldNativeFixedCountableShape432 C D):
    ActualOldNativeFixedCountableShape432 (A.row C) (B.row D) where
  shape i j:=match i with
    | .inl q=>hA.shape q j
    | .inr q=>hC.shape q j
  sameLift i j p:=by cases i with
    | inl q=>exact hA.sameLift q j p
    | inr q=>exact hC.sameLift q j p
  sameReads i j p:=by cases i with
    | inl q=>exact hA.sameReads q j p
    | inr q=>exact hC.sameReads q j p
  sameWeight i j p:=by cases i with
    | inl q=>exact hA.sameWeight q j p
    | inr q=>exact hC.sameWeight q j p

def actualOldNativeLeftShape432 {I J K:Type}{A B:ActualCountableColorPath (I⊕J) K Read}
    (h:ActualOldNativeFixedCountableShape432 A B):ActualOldNativeFixedCountableShape432 A.left B.left:=
  ⟨fun i j=>h.shape (.inl i) j,fun i j p=>h.sameLift (.inl i) j p,
    fun i j p=>h.sameReads (.inl i) j p,fun i j p=>h.sameWeight (.inl i) j p⟩

def actualOldNativeRightShape432 {I J K:Type}{A B:ActualCountableColorPath (I⊕J) K Read}
    (h:ActualOldNativeFixedCountableShape432 A B):ActualOldNativeFixedCountableShape432 A.right B.right:=
  ⟨fun i j=>h.shape (.inr i) j,fun i j p=>h.sameLift (.inr i) j p,
    fun i j p=>h.sameReads (.inr i) j p,fun i j p=>h.sameWeight (.inr i) j p⟩


structure ActualOldNativePrimitiveShape432(A B:ActualOldNativePhysicalWickPrimitiveBank432 n m Read) where
  plus:ActualOldNativeFixedCountableShape432 A.Pplus B.Pplus
  J:ActualOldNativeFixedCountableShape432 A.J B.J
  minus:ActualOldNativeFixedCountableShape432 A.Pminus B.Pminus
  P:ActualOldNativeFixedCountableShape432 A.P B.P
  Pc:ActualOldNativeFixedCountableShape432 A.Pc B.Pc
  M0:ActualOldNativeFixedCountableShape432 A.M0 B.M0
  Mc:ActualOldNativeFixedCountableShape432 A.Mc B.Mc
  Ep:ActualOldNativeFixedCountableShape432 A.Ep B.Ep
  Eh:ActualOldNativeFixedCountableShape432 A.Eh B.Eh

def actualOldNativeDistinctP1PrimitiveShape432
    {S S':ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read}
    {P0 P0' P1 P1':ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read}
    {H H':ActualCountableColorPath (ActualOldNativeSpinSite432 m) (ActualOldNativeSpinSite432 m) Read}
    {KT KT':ActualCountableColorPath (ActualOldNativeSpinSite432 n⊕ActualOldNativeSpinSite432 m) (ActualOldNativeSpinCompression432 n m) Read}
    (hS:ActualOldNativeFixedCountableShape432 S S')(hP1:ActualOldNativeFixedCountableShape432 P1 P1')
    (hH:ActualOldNativeFixedCountableShape432 H H')(hKT:ActualOldNativeFixedCountableShape432 KT KT')(z w:ℂ):
    ActualOldNativePrimitiveShape432
      (actualOldNativeBuildDistinctP1Wick432 S ActualCountableColorPath.one P0 P1 H KT z)
      (actualOldNativeBuildDistinctP1Wick432 S' ActualCountableColorPath.one P0' P1' H' KT' w):=by
  let hAF:=actualOldNativeAFShape432 hS z w
  let hAG:=actualOldNativeAGShape432 hS z w
  let hLeft:=actualOldNativeLeftShape432 hKT
  let hRight:=actualOldNativeRightShape432 hKT
  let hM0:=((refl (ActualCountableColorPath.one : ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read)).mul hLeft).mul hAF
  exact ⟨refl _,refl _,refl _,hP1,(refl _).add (hP1.scale (-1) (-1)),hM0,
    (refl _).add (hM0.scale (-1) (-1)),hRight.mul hAF,(((refl (ActualCountableColorPath.one : ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read)).mul hLeft).mul hAG).mul hH⟩

end
end Step17Source.Occupied.Marked
namespace Step17Source.Occupied.Marked
open ActualOldNativeFixedCountableShape432 MeasureTheory Matrix
noncomputable section
variable {Z I J K Read:Type}[MeasurableSpace Z]
theorem actualOldNativeRowsCoeffMeasurable432
    {A:ActualCountableColorPath I K Read}{B:Z→ActualCountableColorPath I K Read}
    {C:ActualCountableColorPath J K Read}{D:Z→ActualCountableColorPath J K Read}
    (hA:∀z,ActualOldNativeFixedCountableShape432 A (B z))(hC:∀z,ActualOldNativeFixedCountableShape432 C (D z))
    (hAm:ActualOldNativeFixedCoeffMeasurable432 A B hA)(hCm:ActualOldNativeFixedCoeffMeasurable432 C D hC):
    ActualOldNativeFixedCoeffMeasurable432 (A.row C) (fun z=>(B z).row (D z)) (fun z=>actualOldNativeRowsShape432 (hA z) (hC z)):=by
  intro i j p a b
  cases i with
  | inl i=>exact hAm i j p a b
  | inr i=>exact hCm i j p a b
theorem actualOldNativeLeftCoeffMeasurable432
    {A:ActualCountableColorPath (I⊕J) K Read}{B:Z→ActualCountableColorPath (I⊕J) K Read}
    (hA:∀z,ActualOldNativeFixedCountableShape432 A (B z))(hAm:ActualOldNativeFixedCoeffMeasurable432 A B hA):
    ActualOldNativeFixedCoeffMeasurable432 A.left (fun z=>(B z).left) (fun z=>actualOldNativeLeftShape432 (hA z)):=
  fun i j p a b=>hAm (.inl i) j p a b
theorem actualOldNativeRightCoeffMeasurable432
    {A:ActualCountableColorPath (I⊕J) K Read}{B:Z→ActualCountableColorPath (I⊕J) K Read}
    (hA:∀z,ActualOldNativeFixedCountableShape432 A (B z))(hAm:ActualOldNativeFixedCoeffMeasurable432 A B hA):
    ActualOldNativeFixedCoeffMeasurable432 A.right (fun z=>(B z).right) (fun z=>actualOldNativeRightShape432 (hA z)):=
  fun i j p a b=>hAm (.inr i) j p a b

variable {n m:ℕ}
variable {S0:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read}
variable {S:Z→ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read}
def ActualOldNativePrimitiveCoeffMeasurable432(A:ActualOldNativePhysicalWickPrimitiveBank432 n m Read)
    (B:Z→ActualOldNativePhysicalWickPrimitiveBank432 n m Read)
    (h:∀z,ActualOldNativePrimitiveShape432 A (B z)):Prop:=
  ActualOldNativeFixedCoeffMeasurable432 A.Pplus (fun z=>(B z).Pplus) (fun z=>(h z).plus) ∧
  ActualOldNativeFixedCoeffMeasurable432 A.J (fun z=>(B z).J) (fun z=>(h z).J) ∧
  ActualOldNativeFixedCoeffMeasurable432 A.Pminus (fun z=>(B z).Pminus) (fun z=>(h z).minus) ∧
  ActualOldNativeFixedCoeffMeasurable432 A.P (fun z=>(B z).P) (fun z=>(h z).P) ∧
  ActualOldNativeFixedCoeffMeasurable432 A.Pc (fun z=>(B z).Pc) (fun z=>(h z).Pc) ∧
  ActualOldNativeFixedCoeffMeasurable432 A.M0 (fun z=>(B z).M0) (fun z=>(h z).M0) ∧
  ActualOldNativeFixedCoeffMeasurable432 A.Mc (fun z=>(B z).Mc) (fun z=>(h z).Mc) ∧
  ActualOldNativeFixedCoeffMeasurable432 A.Ep (fun z=>(B z).Ep) (fun z=>(h z).Ep) ∧
  ActualOldNativeFixedCoeffMeasurable432 A.Eh (fun z=>(B z).Eh) (fun z=>(h z).Eh)
variable {P00 P10:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read}
variable {P0 P1:Z→ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read}
variable {H0:ActualCountableColorPath (ActualOldNativeSpinSite432 m) (ActualOldNativeSpinSite432 m) Read}
variable {H:Z→ActualCountableColorPath (ActualOldNativeSpinSite432 m) (ActualOldNativeSpinSite432 m) Read}
variable {KT0:ActualCountableColorPath (ActualOldNativeSpinSite432 n⊕ActualOldNativeSpinSite432 m) (ActualOldNativeSpinCompression432 n m) Read}
variable {KT:Z→ActualCountableColorPath (ActualOldNativeSpinSite432 n⊕ActualOldNativeSpinSite432 m) (ActualOldNativeSpinCompression432 n m) Read}
theorem actualOldNativeDistinctP1CoeffMeasurable432
    (hS:∀z,ActualOldNativeFixedCountableShape432 S0 (S z))
    (hP1:∀z,ActualOldNativeFixedCountableShape432 P10 (P1 z))
    (hH:∀z,ActualOldNativeFixedCountableShape432 H0 (H z))
    (hKT:∀z,ActualOldNativeFixedCountableShape432 KT0 (KT z))
    (hSm:ActualOldNativeFixedCoeffMeasurable432 S0 S hS)
    (hP1m:ActualOldNativeFixedCoeffMeasurable432 P10 P1 hP1)
    (hHm:ActualOldNativeFixedCoeffMeasurable432 H0 H hH)
    (hKTm:ActualOldNativeFixedCoeffMeasurable432 KT0 KT hKT)(v w:ℂ):
    ActualOldNativePrimitiveCoeffMeasurable432
      (actualOldNativeBuildDistinctP1Wick432 S0 ActualCountableColorPath.one P00 P10 H0 KT0 v)
      (fun z=>actualOldNativeBuildDistinctP1Wick432 (S z) ActualCountableColorPath.one (P0 z) (P1 z) (H z) (KT z) w)
      (fun z=>actualOldNativeDistinctP1PrimitiveShape432 (hS z) (hP1 z) (hH z) (hKT z) v w):=by
  let hmAF:=actualOldNativeAFCoeffMeasurable432 hS hSm v w
  let hmAG:=actualOldNativeAGCoeffMeasurable432 hS hSm v w
  let hmLeft:=actualOldNativeLeftCoeffMeasurable432 hKT hKTm
  let hmRight:=actualOldNativeRightCoeffMeasurable432 hKT hKTm
  let hm1:=actualOldNativeFixedCoeffConstMeasurable432 (Z:=Z) (ActualCountableColorPath.one : ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read)
  let hmM0:=actualOldNativeFixedCoeffMulMeasurable432 _ _ (actualOldNativeFixedCoeffMulMeasurable432 _ _ hm1 hmLeft) hmAF
  refine ⟨actualOldNativeFixedCoeffConstMeasurable432 _,actualOldNativeFixedCoeffConstMeasurable432 _,actualOldNativeFixedCoeffConstMeasurable432 _,hP1m,?_,hmM0,?_,?_,?_⟩
  · exact actualOldNativeFixedCoeffAddMeasurable432 _ _ (actualOldNativeFixedCoeffConstMeasurable432 _) (actualOldNativeFixedCoeffScaleMeasurable432 hP1 hP1m (-1) (-1))
  · exact actualOldNativeFixedCoeffAddMeasurable432 _ _ (actualOldNativeFixedCoeffConstMeasurable432 _) (actualOldNativeFixedCoeffScaleMeasurable432 _ hmM0 (-1) (-1))
  · exact actualOldNativeFixedCoeffMulMeasurable432 _ _ hmRight hmAF
  · exact actualOldNativeFixedCoeffMulMeasurable432 _ _ (actualOldNativeFixedCoeffMulMeasurable432 _ _ (actualOldNativeFixedCoeffMulMeasurable432 _ _ hm1 hmLeft) hmAG) hHm
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDistinctP1CoeffMeasurable432

namespace Step17Source.Occupied.Marked
open ActualOldNativeFixedCountableShape432 MeasureTheory Matrix
noncomputable section
variable {Z Read:Type}[MeasurableSpace Z]{n m:ℕ}
variable {S0:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read}
variable {S:Z→ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read}
variable {P0 B0:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read}
variable {P B:Z→ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read}
variable {H0:ActualCountableColorPath (ActualOldNativeSpinSite432 m) (ActualOldNativeSpinSite432 m) Read}
variable {H:Z→ActualCountableColorPath (ActualOldNativeSpinSite432 m) (ActualOldNativeSpinSite432 m) Read}
variable {R0:ActualCountableColorPath (ActualOldNativeSpinCompression432 n m) (ActualOldNativeSpinCompression432 n m) Read}
variable {R:Z→ActualCountableColorPath (ActualOldNativeSpinCompression432 n m) (ActualOldNativeSpinCompression432 n m) Read}

def actualOldNativeColorKTShape432
    {S S':ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read}
    {P P' B B':ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read}
    {H H':ActualCountableColorPath (ActualOldNativeSpinSite432 m) (ActualOldNativeSpinSite432 m) Read}
    {R R':ActualCountableColorPath (ActualOldNativeSpinCompression432 n m) (ActualOldNativeSpinCompression432 n m) Read}
    (hS:ActualOldNativeFixedCountableShape432 S S')(hP:ActualOldNativeFixedCountableShape432 P P')
    (hB:ActualOldNativeFixedCountableShape432 B B')(hH:ActualOldNativeFixedCountableShape432 H H')
    (hR:ActualOldNativeFixedCountableShape432 R R')(v w:ℂ):
    ActualOldNativeFixedCountableShape432 (actualOldNativeColorKT432 S P B H R v) (actualOldNativeColorKT432 S' P' B' H' R' w):=
  actualOldNativeRowsShape432
    (mul (mul hP ((actualOldNativeAFShape432 hS (star v) (star w)).mul hB).adj) hR)
    (mul (mul ((refl (ActualCountableColorPath.one : ActualCountableColorPath (ActualOldNativeSpinSite432 m) (ActualOldNativeSpinSite432 m) Read)).add (hH.scale (-1) (-1))) (actualOldNativeAGShape432 hS (star v) (star w)).adj) hR)

theorem actualOldNativeColorKTCoeffMeasurable432
    (hS:∀z,ActualOldNativeFixedCountableShape432 S0 (S z))
    (hP:∀z,ActualOldNativeFixedCountableShape432 P0 (P z))
    (hB:∀z,ActualOldNativeFixedCountableShape432 B0 (B z))
    (hH:∀z,ActualOldNativeFixedCountableShape432 H0 (H z))
    (hR:∀z,ActualOldNativeFixedCountableShape432 R0 (R z))
    (hSm:ActualOldNativeFixedCoeffMeasurable432 S0 S hS)
    (hPm:ActualOldNativeFixedCoeffMeasurable432 P0 P hP)
    (hBm:ActualOldNativeFixedCoeffMeasurable432 B0 B hB)
    (hHm:ActualOldNativeFixedCoeffMeasurable432 H0 H hH)
    (hRm:ActualOldNativeFixedCoeffMeasurable432 R0 R hR)(v w:ℂ):
    ActualOldNativeFixedCoeffMeasurable432 (actualOldNativeColorKT432 S0 P0 B0 H0 R0 v)
      (fun z=>actualOldNativeColorKT432 (S z) (P z) (B z) (H z) (R z) w)
      (fun z=>actualOldNativeColorKTShape432 (hS z) (hP z) (hB z) (hH z) (hR z) v w):=by
  unfold actualOldNativeColorKT432 actualOldNativeColorKTShape432
  dsimp only
  apply actualOldNativeRowsCoeffMeasurable432
  · apply actualOldNativeFixedCoeffMulMeasurable432
    · exact actualOldNativeFixedCoeffMulMeasurable432 _ _ hPm
        (actualOldNativeFixedCoeffAdjMeasurable432 _
          (actualOldNativeFixedCoeffMulMeasurable432 _ _ (actualOldNativeAFCoeffMeasurable432 hS hSm (star v) (star w)) hBm))
    · exact hRm
  · apply actualOldNativeFixedCoeffMulMeasurable432
    · exact actualOldNativeFixedCoeffMulMeasurable432 _ _
        (actualOldNativeFixedCoeffAddMeasurable432 _ _ (actualOldNativeFixedCoeffConstMeasurable432 _)
          (actualOldNativeFixedCoeffScaleMeasurable432 hH hHm (-1) (-1)))
        (actualOldNativeFixedCoeffAdjMeasurable432 _ (actualOldNativeAGCoeffMeasurable432 hS hSm (star v) (star w)))
    · exact hRm
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeColorKTCoeffMeasurable432

namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 ActualOldNativeFixedCountableShape432 MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000
variable {n m:ℕ}[NeZero n][NeZero m]{Read Z:Type}[MeasurableSpace Z]
local instance : DecidableEq (ActualOldNativeSpinCompression432 n m) := Classical.decEq _
variable (L:ℕ)(hL:0<L)(hn:n=L*m)(cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)
variable (readX readF readVs:Link n→List Read)(readC:Link m→List Read)
def actualOldNativeFirstPhysicalKT432(U V:Config n)(W:Config m)(z:ℂ):
    ActualCountableColorPath (ActualOldNativeSpinSite432 n⊕ActualOldNativeSpinSite432 m) (ActualOldNativeSpinCompression432 n m) Read:=
  actualOldNativeColorKT432 (actualOldNativeSmoothColorColumn432 L hL hn U cutF readX a)
    (actualOldNativeBareInitialCutColorProjectionBank432 cutF V readF 1 a) ActualCountableColorPath.one
    (actualOldNativeFirstSmoothBandProjection432 L hL W cutC η K readC a)
    (actualOldNativeFirstPhysicalResolvent432 L hL hn cutF cutC η K a readX readF readC U V W z 0) z
def actualOldNativeFirstPhysicalKTShape432(U V:Config n)(W:Config m)(U' V':Config n)(W':Config m)(z w:ℂ):
    ActualOldNativeFixedCountableShape432
      (actualOldNativeFirstPhysicalKT432 L hL hn cutF cutC η K a readX readF readC U V W z)
      (actualOldNativeFirstPhysicalKT432 L hL hn cutF cutC η K a readX readF readC U' V' W' w):=
  actualOldNativeColorKTShape432 (actualOldNativeSmoothColumnShape432 L hL hn U U' cutF readX a)
    (actualOldNativeBareProjectionShape432 cutF V V' readF 1 a)
    (refl (ActualCountableColorPath.one : ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read))
    (actualOldNativeBandProjectionShape432 (actualOldNativeOccupiedSpinFourier432 L hL .smooth)
      (actualOldNativeOccupiedSpinFourier432 L hL .smooth) W W' cutC η K readC L a)
    (actualOldNativeFirstPhysicalResolventShape432 L hL hn cutF cutC η K a readX readF readC U V W U' V' W' z w 0 0) z w
theorem actualOldNativeFirstPhysicalKTCoeffMeasurable432
    (U0 V0:Config n)(W0:Config m)(U V:Z→Config n)(W:Z→Config m)
    (hU:Measurable U)(hV:Measurable V)(hW:Measurable W)(z w:ℂ):
    ActualOldNativeFixedCoeffMeasurable432
      (actualOldNativeFirstPhysicalKT432 L hL hn cutF cutC η K a readX readF readC U0 V0 W0 z)
      (fun t=>actualOldNativeFirstPhysicalKT432 L hL hn cutF cutC η K a readX readF readC (U t) (V t) (W t) w)
      (fun t=>actualOldNativeFirstPhysicalKTShape432 L hL hn cutF cutC η K a readX readF readC U0 V0 W0 (U t) (V t) (W t) z w):=
  actualOldNativeColorKTCoeffMeasurable432 _ _ _ _ _
    (actualOldNativeSmoothColumnCoeffMeasurable432 L hL hn U0 U hU cutF readX a)
    (actualOldNativeBareProjectionCoeffMeasurable432 V0 V hV cutF readF 1 a)
    (actualOldNativeFixedCoeffConstMeasurable432 _)
    (actualOldNativeBandProjectionCoeffMeasurable432 _ _ W0 W hW cutC η K readC L a)
    (actualOldNativeFirstPhysicalResolventCoeffMeasurable432 L hL hn cutF cutC η K a readX readF readC U0 V0 W0 U V W hU hV hW z w 0) z w

def actualOldNativeFirstPhysicalPrimitive432(U V X:Config n)(W:Config m)(z:ℂ):
    ActualOldNativePhysicalWickPrimitiveBank432 n m Read:=
  actualOldNativeBuildDistinctP1Wick432 (actualOldNativeSmoothColorColumn432 L hL hn U cutF readX a)
    ActualCountableColorPath.one
    (actualOldNativeBareInitialCutColorProjectionBank432 cutF V readF 1 a)
    (actualOldNativeBareInitialCutColorProjectionBank432 cutF X readVs 1 a)
    (actualOldNativeFirstSmoothBandProjection432 L hL W cutC η K readC a)
    (actualOldNativeFirstPhysicalKT432 L hL hn cutF cutC η K a readX readF readC U V W z) z

def actualOldNativeFirstPhysicalPrimitiveShape432(U V X:Config n)(W:Config m)(U' V' X':Config n)(W':Config m)(z w:ℂ):
    ActualOldNativePrimitiveShape432
      (actualOldNativeFirstPhysicalPrimitive432 L hL hn cutF cutC η K a readX readF readVs readC U V X W z)
      (actualOldNativeFirstPhysicalPrimitive432 L hL hn cutF cutC η K a readX readF readVs readC U' V' X' W' w):=
  actualOldNativeDistinctP1PrimitiveShape432
    (actualOldNativeSmoothColumnShape432 L hL hn U U' cutF readX a)
    (actualOldNativeBareProjectionShape432 cutF X X' readVs 1 a)
    (actualOldNativeBandProjectionShape432 (actualOldNativeOccupiedSpinFourier432 L hL .smooth)
      (actualOldNativeOccupiedSpinFourier432 L hL .smooth) W W' cutC η K readC L a)
    (actualOldNativeFirstPhysicalKTShape432 L hL hn cutF cutC η K a readX readF readC U V W U' V' W' z w) z w

theorem actualOldNativeFirstPhysicalPrimitiveCoeffMeasurable432
    (U0 V0 X0:Config n)(W0:Config m)(U V X:Z→Config n)(W:Z→Config m)
    (hU:Measurable U)(hV:Measurable V)(hX:Measurable X)(hW:Measurable W)(z w:ℂ):
    ActualOldNativePrimitiveCoeffMeasurable432
      (actualOldNativeFirstPhysicalPrimitive432 L hL hn cutF cutC η K a readX readF readVs readC U0 V0 X0 W0 z)
      (fun t=>actualOldNativeFirstPhysicalPrimitive432 L hL hn cutF cutC η K a readX readF readVs readC (U t) (V t) (X t) (W t) w)
      (fun t=>actualOldNativeFirstPhysicalPrimitiveShape432 L hL hn cutF cutC η K a readX readF readVs readC U0 V0 X0 W0 (U t) (V t) (X t) (W t) z w):=
  actualOldNativeDistinctP1CoeffMeasurable432 _ _ _ _
    (actualOldNativeSmoothColumnCoeffMeasurable432 L hL hn U0 U hU cutF readX a)
    (actualOldNativeBareProjectionCoeffMeasurable432 X0 X hX cutF readVs 1 a)
    (actualOldNativeBandProjectionCoeffMeasurable432 _ _ W0 W hW cutC η K readC L a)
    (actualOldNativeFirstPhysicalKTCoeffMeasurable432 L hL hn cutF cutC η K a readX readF readC U0 V0 W0 U V W hU hV hW z w) z w
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstPhysicalKTCoeffMeasurable432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstPhysicalPrimitiveCoeffMeasurable432

namespace Step17Source.Occupied.Marked
open ActualOldNativeFixedCountableShape432
noncomputable section
variable {I J K Read:Type}
theorem actualOldNativeRowsShapeComp432
    {A B C:ActualCountableColorPath I K Read}{D E F:ActualCountableColorPath J K Read}
    {hAB:ActualOldNativeFixedCountableShape432 A B}{hBC:ActualOldNativeFixedCountableShape432 B C}
    {hAC:ActualOldNativeFixedCountableShape432 A C}
    {hDE:ActualOldNativeFixedCountableShape432 D E}{hEF:ActualOldNativeFixedCountableShape432 E F}
    {hDF:ActualOldNativeFixedCountableShape432 D F}
    (h₁:ActualOldNativeShapeComp432 hAB hBC hAC)(h₂:ActualOldNativeShapeComp432 hDE hEF hDF):
    ActualOldNativeShapeComp432 (actualOldNativeRowsShape432 hAB hDE)
      (actualOldNativeRowsShape432 hBC hEF) (actualOldNativeRowsShape432 hAC hDF):=by
  intro i j p
  cases i with
  | inl i=>exact h₁ i j p
  | inr i=>exact h₂ i j p
theorem actualOldNativeLeftShapeComp432
    {A B C:ActualCountableColorPath (I⊕J) K Read}
    {hAB:ActualOldNativeFixedCountableShape432 A B}{hBC:ActualOldNativeFixedCountableShape432 B C}
    {hAC:ActualOldNativeFixedCountableShape432 A C}(h:ActualOldNativeShapeComp432 hAB hBC hAC):
    ActualOldNativeShapeComp432 (actualOldNativeLeftShape432 hAB) (actualOldNativeLeftShape432 hBC) (actualOldNativeLeftShape432 hAC):=
  fun i j p=>h (.inl i) j p
theorem actualOldNativeRightShapeComp432
    {A B C:ActualCountableColorPath (I⊕J) K Read}
    {hAB:ActualOldNativeFixedCountableShape432 A B}{hBC:ActualOldNativeFixedCountableShape432 B C}
    {hAC:ActualOldNativeFixedCountableShape432 A C}(h:ActualOldNativeShapeComp432 hAB hBC hAC):
    ActualOldNativeShapeComp432 (actualOldNativeRightShape432 hAB) (actualOldNativeRightShape432 hBC) (actualOldNativeRightShape432 hAC):=
  fun i j p=>h (.inr i) j p

variable {n m:ℕ}[NeZero n][NeZero m]
variable {S T U:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read}
variable {hST:ActualOldNativeFixedCountableShape432 S T}{hTU:ActualOldNativeFixedCountableShape432 T U}
variable {hSU:ActualOldNativeFixedCountableShape432 S U}
variable {P Q R B C D:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read}
variable {H I' J':ActualCountableColorPath (ActualOldNativeSpinSite432 m) (ActualOldNativeSpinSite432 m) Read}
variable {hPQ:ActualOldNativeFixedCountableShape432 P Q}{hQR:ActualOldNativeFixedCountableShape432 Q R}
variable {hPR:ActualOldNativeFixedCountableShape432 P R}
variable {hBC:ActualOldNativeFixedCountableShape432 B C}{hCD:ActualOldNativeFixedCountableShape432 C D}
variable {hBD:ActualOldNativeFixedCountableShape432 B D}
variable {hHI:ActualOldNativeFixedCountableShape432 H I'}{hIJ:ActualOldNativeFixedCountableShape432 I' J'}
variable {hHJ:ActualOldNativeFixedCountableShape432 H J'}
variable {A0 A1 A2:ActualCountableColorPath (ActualOldNativeSpinCompression432 n m) (ActualOldNativeSpinCompression432 n m) Read}
variable {hA01:ActualOldNativeFixedCountableShape432 A0 A1}{hA12:ActualOldNativeFixedCountableShape432 A1 A2}
variable {hA02:ActualOldNativeFixedCountableShape432 A0 A2}
theorem actualOldNativeColorKTShapeComp432(v w z:ℂ)
    (hS:ActualOldNativeShapeComp432 hST hTU hSU)
    (hP:ActualOldNativeShapeComp432 hPQ hQR hPR)
    (hB:ActualOldNativeShapeComp432 hBC hCD hBD)
    (hH:ActualOldNativeShapeComp432 hHI hIJ hHJ)
    (hA:ActualOldNativeShapeComp432 hA01 hA12 hA02):
    ActualOldNativeShapeComp432 (actualOldNativeColorKTShape432 hST hPQ hBC hHI hA01 v w)
      (actualOldNativeColorKTShape432 hTU hQR hCD hIJ hA12 w z)
      (actualOldNativeColorKTShape432 hSU hPR hBD hHJ hA02 v z):=by
  unfold actualOldNativeColorKTShape432
  exact actualOldNativeRowsShapeComp432
    (actualOldNativeShapeCompMul432 (actualOldNativeShapeCompMul432 hP
      (actualOldNativeShapeCompAdj432 (actualOldNativeShapeCompMul432 (actualOldNativeAFShapeComp432 _ _ _ hS) hB))) hA)
    (actualOldNativeShapeCompMul432 (actualOldNativeShapeCompMul432
      (actualOldNativeShapeCompAdd432 (actualOldNativeShapeCompRefl432 _) (actualOldNativeShapeCompScale432 _ _ _ hH))
      (actualOldNativeShapeCompAdj432 (actualOldNativeAGShapeComp432 _ _ _ hS))) hA)
end
end Step17Source.Occupied.Marked

namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 ActualOldNativeFixedCountableShape432
noncomputable section
set_option maxHeartbeats 1800000
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
local instance : DecidableEq (ActualOldNativeSpinCompression432 n m) := Classical.decEq _
variable (L:ℕ)(hL:0<L)(hn:n=L*m)(cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)
variable (readX readF readVs:Link n→List Read)(readC:Link m→List Read)
theorem actualOldNativeFirstPhysicalResidualShapeComp432
    (U0 V0:Config n)(W0:Config m)(U1 V1:Config n)(W1:Config m)
    (U2 V2:Config n)(W2:Config m)(v w z ζ ξ ω:ℂ):
    ActualOldNativeShapeComp432
      (actualOldNativeFirstPhysicalResidualShape432 L hL hn cutF cutC η K a readX readF readC U0 V0 W0 U1 V1 W1 v w ζ ξ)
      (actualOldNativeFirstPhysicalResidualShape432 L hL hn cutF cutC η K a readX readF readC U1 V1 W1 U2 V2 W2 w z ξ ω)
      (actualOldNativeFirstPhysicalResidualShape432 L hL hn cutF cutC η K a readX readF readC U0 V0 W0 U2 V2 W2 v z ζ ω):=
  actualOldNativeFirstPhysicalProductShapeComp432 L hL hn cutF cutC η K a readX readF readC U0 V0 W0 U1 V1 W1 U2 V2 W2 v w z ζ ξ ω
theorem actualOldNativeFirstPhysicalResolventShapeComp432
    (U0 V0:Config n)(W0:Config m)(U1 V1:Config n)(W1:Config m)
    (U2 V2:Config n)(W2:Config m)(v w z ζ ξ ω:ℂ):
    ActualOldNativeShapeComp432
      (actualOldNativeFirstPhysicalResolventShape432 L hL hn cutF cutC η K a readX readF readC U0 V0 W0 U1 V1 W1 v w ζ ξ)
      (actualOldNativeFirstPhysicalResolventShape432 L hL hn cutF cutC η K a readX readF readC U1 V1 W1 U2 V2 W2 w z ξ ω)
      (actualOldNativeFirstPhysicalResolventShape432 L hL hn cutF cutC η K a readX readF readC U0 V0 W0 U2 V2 W2 v z ζ ω):=by
  unfold actualOldNativeFirstPhysicalResolventShape432
  apply actualOldNativeShapeCompMul432
  · exact actualOldNativeCorrectorShapeComp432 1 L (by decide) hL hn ζ ξ ω U0 U1 U2 cutF readX a
  · apply actualOldNativeShapeCompSeries432
    intro k
    exact actualOldNativeShapeCompPow432
      (actualOldNativeFirstPhysicalResidualShapeComp432 L hL hn cutF cutC η K a readX readF readC U0 V0 W0 U1 V1 W1 U2 V2 W2 v w z ζ ξ ω) k
theorem actualOldNativeFirstPhysicalKTShapeComp432
    (U0 V0:Config n)(W0:Config m)(U1 V1:Config n)(W1:Config m)
    (U2 V2:Config n)(W2:Config m)(v w z:ℂ):
    ActualOldNativeShapeComp432
      (actualOldNativeFirstPhysicalKTShape432 L hL hn cutF cutC η K a readX readF readC U0 V0 W0 U1 V1 W1 v w)
      (actualOldNativeFirstPhysicalKTShape432 L hL hn cutF cutC η K a readX readF readC U1 V1 W1 U2 V2 W2 w z)
      (actualOldNativeFirstPhysicalKTShape432 L hL hn cutF cutC η K a readX readF readC U0 V0 W0 U2 V2 W2 v z):=
  actualOldNativeColorKTShapeComp432 v w z
    (actualOldNativeSmoothColumnShapeComp432 L hL hn U0 U1 U2 cutF readX a)
    (actualOldNativeBareProjectionShapeComp432 cutF V0 V1 V2 readF 1 a)
    (actualOldNativeShapeCompRefl432 _)
    (actualOldNativeBandProjectionShapeComp432 _ _ _ W0 W1 W2 cutC η K readC L a)
    (actualOldNativeFirstPhysicalResolventShapeComp432 L hL hn cutF cutC η K a readX readF readC U0 V0 W0 U1 V1 W1 U2 V2 W2 v w z 0 0 0)
theorem actualOldNativeFirstPhysicalPrimitiveEndShapeComp432
    (U0 V0 X0:Config n)(W0:Config m)(U1 V1 X1:Config n)(W1:Config m)
    (U2 V2 X2:Config n)(W2:Config m)(v w z:ℂ):
    let h01:=actualOldNativeFirstPhysicalPrimitiveShape432 L hL hn cutF cutC η K a readX readF readVs readC U0 V0 X0 W0 U1 V1 X1 W1 v w
    let h12:=actualOldNativeFirstPhysicalPrimitiveShape432 L hL hn cutF cutC η K a readX readF readVs readC U1 V1 X1 W1 U2 V2 X2 W2 w z
    let h02:=actualOldNativeFirstPhysicalPrimitiveShape432 L hL hn cutF cutC η K a readX readF readVs readC U0 V0 X0 W0 U2 V2 X2 W2 v z
    ActualOldNativeShapeComp432 h01.Ep h12.Ep h02.Ep ∧ ActualOldNativeShapeComp432 h01.Eh h12.Eh h02.Eh:=by
  dsimp only
  let hKT:=actualOldNativeFirstPhysicalKTShapeComp432 L hL hn cutF cutC η K a readX readF readC U0 V0 W0 U1 V1 W1 U2 V2 W2 v w z
  let hS:=actualOldNativeSmoothColumnShapeComp432 L hL hn U0 U1 U2 cutF readX a
  let hH:=actualOldNativeBandProjectionShapeComp432 (actualOldNativeOccupiedSpinFourier432 L hL .smooth)
    (actualOldNativeOccupiedSpinFourier432 L hL .smooth) (actualOldNativeOccupiedSpinFourier432 L hL .smooth) W0 W1 W2 cutC η K readC L a
  constructor
  · exact actualOldNativeShapeCompMul432 (actualOldNativeRightShapeComp432 hKT) (actualOldNativeAFShapeComp432 v w z hS)
  · exact actualOldNativeShapeCompMul432 (actualOldNativeShapeCompMul432
      (actualOldNativeShapeCompMul432 (actualOldNativeShapeCompRefl432 _) (actualOldNativeLeftShapeComp432 hKT))
      (actualOldNativeAGShapeComp432 v w z hS)) hH
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstPhysicalKTShapeComp432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstPhysicalPrimitiveEndShapeComp432
/-! Original exact first sharp open-end path bank. Subtract full flat
factorized product at its physical lift before taking abs, then add the
same original free cell end Fourier path once. Separate P1 unaffected.
No assertion of sharp row norm without actual uniform estimates. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeSignedPathStokes948
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
open Matrix MeasureTheory
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}

def actualOldNativeCellCoarseBand432(W L:ℕ)(hW:0<W)(hL:0<L)(p:HistMomentum):Matrix (Fin 4) (Fin 4) ℂ:=
  actualOldNativeRegularBandProjection432 (L*W) (Nat.mul_pos hL hW) .smooth p

def actualOldNativeCellKrow432(W L:ℕ)(hW:0<W)(hL:0<L)(p:HistMomentum):
    Matrix (ActualOldNativeCellSpin432 L) (ActualOldNativeCellCompression432 L) ℂ:=
  actualOldNativeCellFineBand432 W L hW .smooth p*(actualOldNativeCellAF432 L (-p))ᵀ*
    actualOldNativeCellCompressionResolvent432 W L hW hL 0 p

def actualOldNativeCellTrow432(W L:ℕ)(hW:0<W)(hL:0<L)(p:HistMomentum):
    Matrix (Fin 4) (ActualOldNativeCellCompression432 L) ℂ:=
  (1-actualOldNativeCellCoarseBand432 W L hW hL p)*(actualOldNativeCellAG432 L (-p))ᵀ*
    actualOldNativeCellCompressionResolvent432 W L hW hL 0 p

def actualOldNativeCellParticleEndSymbol432(W L:ℕ)(hW:0<W)(hL:0<L)(p:HistMomentum):
    Matrix (Fin 4) (ActualOldNativeCellSpin432 L) ℂ:=
  actualOldNativeCellTrow432 W L hW hL p*actualOldNativeCellAF432 L p

def actualOldNativeCellHoleEndSymbol432(W L:ℕ)(hW:0<W)(hL:0<L)(p:HistMomentum):
    Matrix (ActualOldNativeCellSpin432 L) (Fin 4) ℂ:=
  actualOldNativeCellKrow432 W L hW hL p*actualOldNativeCellAG432 L p*actualOldNativeCellCoarseBand432 W L hW hL p

def actualOldNativeFineCellIndex432(L:ℕ)(hL:0<L)(x:(ActualOldNativeSpinSite432 n)):ActualOldNativeCellSpin432 L:=
  (fun i=>⟨((coord x.1 i).val+(L-1)/2)%L,Nat.mod_lt _ hL⟩,x.2)

def actualOldNativeFreeEndLift432(L:ℕ)(hL:0<L)(x:(ActualOldNativeSpinSite432 n))(d:LiftVector)(particle:Bool):LiftVector:=
  fun i=>(L:ℤ)*d i+(if particle then 1 else -1)*actualOldNativeCellCentered432 L (actualOldNativeFineCellIndex432 L hL x).1 i

def actualOldNativeFreeEndFourier432 {I J:Type}(F:HistMomentum→Matrix I J ℂ)(d:LiftVector)(i:I)(j:J):ℂ:=
  ((1/(2*Real.pi)^4:ℝ):ℂ)*
    ∫p in physicalMomentumBox,Complex.exp (-Complex.I*(dotLift p d:ℂ))*F (fun μ=>(p μ:ℂ)) i j

def actualOldNativeFreeParticleEndBank432(W L:ℕ)(hW:0<W)(hL:0<L)(hn:n=L*m)
    (X:Config n)(cut:NativeSite n)(readF:Link n→List Read)(a:ℝ):ActualCountableColorPath (ActualOldNativeSpinSite432 m) (ActualOldNativeSpinSite432 n) Read where
  Path _ _:=LiftVector
  coeff i j d:=
    let x:=fineCenter L hL hn i.1
    let route:=canonicalRoute (actualOldNativeFreeEndLift432 L hL j d true)
    if endSigned x route=j.1 then
      (actualOldNativeFreeEndFourier432 (actualOldNativeCellParticleEndSymbol432 W L hW hL) d i.2
        (actualOldNativeFineCellIndex432 L hL j)*actualOldNativeCutReadPhase432 cut (actualRouteReads x route)) •
      actualOldNativeAdjointBlock432 (signedTransport X x route)
    else 0
  lift _ j d:=actualOldNativeFreeEndLift432 L hL j d true
  reads i j d:=(actualRouteReads (fineCenter L hL hn i.1)
    (canonicalRoute (actualOldNativeFreeEndLift432 L hL j d true))).flatMap readF
  weight _ j d:=Real.exp (a*(canonicalRoute (actualOldNativeFreeEndLift432 L hL j d true)).length)
  weight_nonneg _ _ _:=(Real.exp_pos _).le

def actualOldNativeFreeHoleEndBank432(W L:ℕ)(hW:0<W)(hL:0<L)(hn:n=L*m)
    (X:Config n)(cut:NativeSite n)(readF:Link n→List Read)(a:ℝ):ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read where
  Path _ _:=LiftVector
  coeff i j d:=
    let route:=canonicalRoute (actualOldNativeFreeEndLift432 L hL i d false)
    if endSigned i.1 route=fineCenter L hL hn j.1 then
      (actualOldNativeFreeEndFourier432 (actualOldNativeCellHoleEndSymbol432 W L hW hL) d
        (actualOldNativeFineCellIndex432 L hL i) j.2*actualOldNativeCutReadPhase432 cut (actualRouteReads i.1 route)) •
      actualOldNativeAdjointBlock432 (signedTransport X i.1 route)
    else 0
  lift i _ d:=actualOldNativeFreeEndLift432 L hL i d false
  reads i _ d:=(actualRouteReads i.1 (canonicalRoute (actualOldNativeFreeEndLift432 L hL i d false))).flatMap readF
  weight i _ d:=Real.exp (a*(canonicalRoute (actualOldNativeFreeEndLift432 L hL i d false)).length)
  weight_nonneg _ _ _:=(Real.exp_pos _).le

def actualOldNativeGroupedEndDifference432 {I J:Type}
    (raw flat:ActualCountableColorPath I J Read)(shape:∀i j,raw.Path i j≃flat.Path i j)
    (site:I→Site n)(X:Config n)(readF:Link n→List Read)(a:ℝ):ActualCountableColorPath I J Read where
  Path:=raw.Path
  coeff i j p:=raw.coeff i j p-flat.coeff i j (shape i j p)*
    actualOldNativeAdjointBlock432 (signedTransport X (site i) (canonicalRoute (raw.lift i j p)))
  lift:=raw.lift
  reads i j p:=raw.reads i j p++(actualRouteReads (site i) (canonicalRoute (raw.lift i j p))).flatMap readF
  weight i j p:=raw.weight i j p*Real.exp (a*(canonicalRoute (raw.lift i j p)).length)
  weight_nonneg i j p:=mul_nonneg (raw.weight_nonneg i j p) (Real.exp_pos _).le

def actualOldNativeGroupedEndShape432 {I J:Type}
    {raw raw' flat flat':ActualCountableColorPath I J Read}
    (h:ActualOldNativeFixedCountableShape432 raw raw')
    (s:∀i j,raw.Path i j≃flat.Path i j)(s':∀i j,raw'.Path i j≃flat'.Path i j)
    (site:I→Site n)(U V:Config n)(readF:Link n→List Read)(a:ℝ):
    ActualOldNativeFixedCountableShape432 (actualOldNativeGroupedEndDifference432 raw flat s site U readF a)
      (actualOldNativeGroupedEndDifference432 raw' flat' s' site V readF a) where
  shape:=h.shape
  sameLift:=h.sameLift
  sameReads i j p:=by
    change raw.reads i j p++(actualRouteReads (site i) (canonicalRoute (raw.lift i j p))).flatMap readF=
      raw'.reads i j (h.shape i j p)++(actualRouteReads (site i) (canonicalRoute (raw'.lift i j (h.shape i j p)))).flatMap readF
    rw [h.sameReads,h.sameLift]
  sameWeight i j p:=by
    change raw.weight i j p*Real.exp (a*(canonicalRoute (raw.lift i j p)).length)=
      raw'.weight i j (h.shape i j p)*Real.exp (a*(canonicalRoute (raw'.lift i j (h.shape i j p))).length)
    rw [h.sameWeight,h.sameLift]

def actualOldNativeFreeParticleShape432(W L:ℕ)(hW:0<W)(hL:0<L)(hn:n=L*m)
    (U V:Config n)(cut:NativeSite n)(readMap:Link n→List Read)(a:ℝ):
    ActualOldNativeFixedCountableShape432 (actualOldNativeFreeParticleEndBank432 W L hW hL hn U cut readMap a)
      (actualOldNativeFreeParticleEndBank432 W L hW hL hn V cut readMap a) where
  shape _ _:=Equiv.refl _
  sameLift _ _ _:=rfl
  sameReads _ _ _:=rfl
  sameWeight _ _ _:=rfl

def actualOldNativeFreeHoleShape432(W L:ℕ)(hW:0<W)(hL:0<L)(hn:n=L*m)
    (U V:Config n)(cut:NativeSite n)(readMap:Link n→List Read)(a:ℝ):
    ActualOldNativeFixedCountableShape432 (actualOldNativeFreeHoleEndBank432 W L hW hL hn U cut readMap a)
      (actualOldNativeFreeHoleEndBank432 W L hW hL hn V cut readMap a) where
  shape _ _:=Equiv.refl _
  sameLift _ _ _:=rfl
  sameReads _ _ _:=rfl
  sameWeight _ _ _:=rfl


end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFreeParticleEndBank432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFreeHoleEndBank432
#print axioms Step17Source.Occupied.Marked.actualOldNativeGroupedEndShape432
/-! Original exact first sharp open-end path bank. Subtract full flat
factorized product at its physical lift before taking abs, then add the
same original free cell end Fourier path once. Separate P1 unaffected.
No assertion of sharp row norm without actual uniform estimates. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeSignedPathStokes948
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
open Matrix MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option quotPrecheck false
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}

def actualOldNativeReplaceSharpEndBank432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (raw flat:ActualOldNativePhysicalWickPrimitiveBank432 n m Read)
    (h:ActualOldNativePrimitiveShape432 raw flat)(U:Config n)(cutF:NativeSite n)
    (readX:Link n→List Read)(a:ℝ):ActualOldNativePhysicalWickPrimitiveBank432 n m Read:=
  let ep:=actualOldNativeGroupedEndDifference432 raw.Ep flat.Ep h.Ep.shape
    (fun i=>fineCenter L hL hn i.1) U readX a
  let eh:=actualOldNativeGroupedEndDifference432 raw.Eh flat.Eh h.Eh.shape Prod.fst U readX a
  ⟨raw.Pplus,raw.J,raw.Pminus,raw.P,raw.Pc,raw.M0,raw.Mc,
    (actualOldNativeFreeParticleEndBank432 1 L (by decide) hL hn U cutF readX a).add ep,
    (actualOldNativeFreeHoleEndBank432 1 L (by decide) hL hn U cutF readX a).add eh⟩

def actualOldNativeReplaceSharpEndShape432(L:ℕ)(hL:0<L)(hn:n=L*m)
    {raw raw' flat:ActualOldNativePhysicalWickPrimitiveBank432 n m Read}
    (h:ActualOldNativePrimitiveShape432 raw raw')
    (hp:ActualOldNativePrimitiveShape432 raw flat)(hq:ActualOldNativePrimitiveShape432 raw' flat)
    (U V:Config n)(cutF:NativeSite n)(readX:Link n→List Read)(a:ℝ):
    ActualOldNativePrimitiveShape432
      (actualOldNativeReplaceSharpEndBank432 L hL hn raw flat hp U cutF readX a)
      (actualOldNativeReplaceSharpEndBank432 L hL hn raw' flat hq V cutF readX a):=
  ⟨h.plus,h.J,h.minus,h.P,h.Pc,h.M0,h.Mc,
    (actualOldNativeFreeParticleShape432 1 L (by decide) hL hn U V cutF readX a).add
      (actualOldNativeGroupedEndShape432 h.Ep hp.Ep.shape hq.Ep.shape (fun i=>fineCenter L hL hn i.1) U V readX a),
    (actualOldNativeFreeHoleShape432 1 L (by decide) hL hn U V cutF readX a).add
      (actualOldNativeGroupedEndShape432 h.Eh hp.Eh.shape hq.Eh.shape Prod.fst U V readX a)⟩

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeReplaceSharpEndBank432
#print axioms Step17Source.Occupied.Marked.actualOldNativeReplaceSharpEndShape432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualRepairCompatiblePair851 ActualOldNativeFixedCountableShape432 MeasureTheory Matrix
noncomputable section
set_option maxHeartbeats 2200000
variable {n m:ℕ}[NeZero n][NeZero m]{Read Z:Type}[MeasurableSpace Z]
local instance : DecidableEq (ActualOldNativeSpinCompression432 n m) := Classical.decEq _
theorem actualOldNativeFreeParticleCoeffMeasurable432(W L:ℕ)(hW:0<W)(hL:0<L)(hn:n=L*m)
    (U0:Config n)(U:Z→Config n)(hU:Measurable U)(cut:NativeSite n)(rm:Link n→List Read)(a:ℝ):
    ActualOldNativeFixedCoeffMeasurable432 (actualOldNativeFreeParticleEndBank432 W L hW hL hn U0 cut rm a)
      (fun z=>actualOldNativeFreeParticleEndBank432 W L hW hL hn (U z) cut rm a)
      (fun z=>actualOldNativeFreeParticleShape432 W L hW hL hn U0 (U z) cut rm a):=by
  intro i j p c d
  let x:=fineCenter L hL hn i.1
  let route:=canonicalRoute (actualOldNativeFreeEndLift432 L hL j p true)
  change Measurable (fun z=>(if endSigned x route=j.1 then
    (actualOldNativeFreeEndFourier432 (actualOldNativeCellParticleEndSymbol432 W L hW hL) p i.2
      (actualOldNativeFineCellIndex432 L hL j)*actualOldNativeCutReadPhase432 cut (actualRouteReads x route)) •
    actualOldNativeAdjointBlock432 (signedTransport (U z) x route) else 0) c d)
  by_cases h:endSigned x route=j.1
  · simp only [if_pos h,Matrix.smul_apply,smul_eq_mul]
    exact measurable_const.mul (actualOldNativeAdjointPathEntryMeasurable432 U hU x route c d)
  · simp only [if_neg h]
    exact measurable_const
theorem actualOldNativeFreeHoleCoeffMeasurable432(W L:ℕ)(hW:0<W)(hL:0<L)(hn:n=L*m)
    (U0:Config n)(U:Z→Config n)(hU:Measurable U)(cut:NativeSite n)(rm:Link n→List Read)(a:ℝ):
    ActualOldNativeFixedCoeffMeasurable432 (actualOldNativeFreeHoleEndBank432 W L hW hL hn U0 cut rm a)
      (fun z=>actualOldNativeFreeHoleEndBank432 W L hW hL hn (U z) cut rm a)
      (fun z=>actualOldNativeFreeHoleShape432 W L hW hL hn U0 (U z) cut rm a):=by
  intro i j p c d
  let route:=canonicalRoute (actualOldNativeFreeEndLift432 L hL i p false)
  change Measurable (fun z=>(if endSigned i.1 route=fineCenter L hL hn j.1 then
    (actualOldNativeFreeEndFourier432 (actualOldNativeCellHoleEndSymbol432 W L hW hL) p
      (actualOldNativeFineCellIndex432 L hL i) j.2*actualOldNativeCutReadPhase432 cut (actualRouteReads i.1 route)) •
    actualOldNativeAdjointBlock432 (signedTransport (U z) i.1 route) else 0) c d)
  by_cases h:endSigned i.1 route=fineCenter L hL hn j.1
  · simp only [if_pos h,Matrix.smul_apply,smul_eq_mul]
    exact measurable_const.mul (actualOldNativeAdjointPathEntryMeasurable432 U hU i.1 route c d)
  · simp only [if_neg h]
    exact measurable_const

theorem actualOldNativeGroupedEndCoeffMeasurable432 {I J:Type}
    {A B:ActualCountableColorPath I J Read}{C:Z→ActualCountableColorPath I J Read}
    (hRaw:∀z,ActualOldNativeFixedCountableShape432 A (C z))
    (hA:ActualOldNativeFixedCoeffMeasurable432 A C hRaw)
    (hFlat:ActualOldNativeFixedCountableShape432 A B)
    (hCF:∀z,ActualOldNativeFixedCountableShape432 (C z) B)
    (hc:∀z,ActualOldNativeShapeComp432 (hRaw z) (hCF z) hFlat)
    (site:I→Site n)(U0:Config n)(U:Z→Config n)(hU:Measurable U)(rm:Link n→List Read)(a:ℝ):
    ActualOldNativeFixedCoeffMeasurable432
      (actualOldNativeGroupedEndDifference432 A B hFlat.shape site U0 rm a)
      (fun z=>actualOldNativeGroupedEndDifference432 (C z) B (hCF z).shape site (U z) rm a)
      (fun z=>actualOldNativeGroupedEndShape432 (hRaw z) hFlat.shape (hCF z).shape site U0 (U z) rm a):=by
  intro i j p c d
  change Measurable (fun z=>((C z).coeff i j ((hRaw z).shape i j p)-
    B.coeff i j ((hCF z).shape i j ((hRaw z).shape i j p))*
    actualOldNativeAdjointBlock432 (signedTransport (U z) (site i)
      (canonicalRoute ((C z).lift i j ((hRaw z).shape i j p))))) c d)
  have he:∀z,(hCF z).shape i j ((hRaw z).shape i j p)=hFlat.shape i j p:=fun z=>hc z i j p
  simp_rw [he,← (hRaw _).sameLift i j p,Matrix.sub_apply,Matrix.mul_apply]
  exact (hA i j p c d).sub (Finset.measurable_fun_sum _ (fun k _=>measurable_const.mul
    (actualOldNativeAdjointPathEntryMeasurable432 U hU _ _ k d)))

variable (L:ℕ)(hL:0<L)(hn:n=L*m)(cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)
variable (readX readF readVs:Link n→List Read)(readC:Link m→List Read)
def actualOldNativeFirstPhysicalSharp432(U V X:Config n)(W:Config m)(z:ℂ):
    ActualOldNativePhysicalWickPrimitiveBank432 n m Read:=
  actualOldNativeReplaceSharpEndBank432 L hL hn
    (actualOldNativeFirstPhysicalPrimitive432 L hL hn cutF cutC η K a readX readF readVs readC U V X W z)
    (actualOldNativeFirstPhysicalPrimitive432 L hL hn cutF cutC η K a readX readF readVs readC (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) 0)
    (actualOldNativeFirstPhysicalPrimitiveShape432 L hL hn cutF cutC η K a readX readF readVs readC U V X W (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) z 0)
    U cutF readX a

def actualOldNativeFirstPhysicalSharpShape432(U V X:Config n)(W:Config m)(U' V' X':Config n)(W':Config m)(z w:ℂ):
    ActualOldNativePrimitiveShape432
      (actualOldNativeFirstPhysicalSharp432 L hL hn cutF cutC η K a readX readF readVs readC U V X W z)
      (actualOldNativeFirstPhysicalSharp432 L hL hn cutF cutC η K a readX readF readVs readC U' V' X' W' w):=
  actualOldNativeReplaceSharpEndShape432 L hL hn
    (actualOldNativeFirstPhysicalPrimitiveShape432 L hL hn cutF cutC η K a readX readF readVs readC U V X W U' V' X' W' z w)
    (actualOldNativeFirstPhysicalPrimitiveShape432 L hL hn cutF cutC η K a readX readF readVs readC U V X W (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) z 0)
    (actualOldNativeFirstPhysicalPrimitiveShape432 L hL hn cutF cutC η K a readX readF readVs readC U' V' X' W' (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) w 0)
    U U' cutF readX a

theorem actualOldNativeFirstPhysicalSharpCoeffMeasurable432
    (U0 V0 X0:Config n)(W0:Config m)(U V X:Z→Config n)(W:Z→Config m)
    (hU:Measurable U)(hV:Measurable V)(hX:Measurable X)(hW:Measurable W)(z w:ℂ):
    ActualOldNativePrimitiveCoeffMeasurable432
      (actualOldNativeFirstPhysicalSharp432 L hL hn cutF cutC η K a readX readF readVs readC U0 V0 X0 W0 z)
      (fun t=>actualOldNativeFirstPhysicalSharp432 L hL hn cutF cutC η K a readX readF readVs readC (U t) (V t) (X t) (W t) w)
      (fun t=>actualOldNativeFirstPhysicalSharpShape432 L hL hn cutF cutC η K a readX readF readVs readC U0 V0 X0 W0 (U t) (V t) (X t) (W t) z w):=by
  have hm:=actualOldNativeFirstPhysicalPrimitiveCoeffMeasurable432 L hL hn cutF cutC η K a readX readF readVs readC U0 V0 X0 W0 U V X W hU hV hX hW z w
  have hc:=fun t=>actualOldNativeFirstPhysicalPrimitiveEndShapeComp432 L hL hn cutF cutC η K a readX readF readVs readC U0 V0 X0 W0 (U t) (V t) (X t) (W t) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) z w 0
  rcases hm with ⟨hplus,hJ,hminus,hP,hPc,hM0,hMc,hEp,hEh⟩
  refine ⟨hplus,hJ,hminus,hP,hPc,hM0,hMc,?_,?_⟩
  · exact actualOldNativeFixedCoeffAddMeasurable432 _ _
      (actualOldNativeFreeParticleCoeffMeasurable432 1 L (by decide) hL hn U0 U hU cutF readX a)
      (actualOldNativeGroupedEndCoeffMeasurable432 _ hEp _ _ (fun t=>(hc t).1)
        (fun i=>fineCenter L hL hn i.1) U0 U hU readX a)
  · exact actualOldNativeFixedCoeffAddMeasurable432 _ _
      (actualOldNativeFreeHoleCoeffMeasurable432 1 L (by decide) hL hn U0 U hU cutF readX a)
      (actualOldNativeGroupedEndCoeffMeasurable432 _ hEh _ _ (fun t=>(hc t).2)
        Prod.fst U0 U hU readX a)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFreeParticleCoeffMeasurable432
#print axioms Step17Source.Occupied.Marked.actualOldNativeGroupedEndCoeffMeasurable432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstPhysicalSharpCoeffMeasurable432

