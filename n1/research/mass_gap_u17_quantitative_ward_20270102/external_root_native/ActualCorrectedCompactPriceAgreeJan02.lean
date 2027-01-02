import ActualCorrectedCompactFullFactoryJan02
import ActualCorrectedStaticPriceIsoJan02
import ActualOldRectangularPathLiftIso432

/-! Exact positive price transport through the original AF/AG,
Gram, compression, KT, and sharp raw/flat paired paths.
This is equality of the upper price on original labels, not
of the actual off-chart physical coefficients. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
namespace ActualColorLabelMajorantJan02
variable {N M:ℕ+}{Read:Type}

theorem priceAgree_refl {I J:Type}{A:ActualCountableColorPath I J Read}
    (p:ActualColorLabelMajorantJan02 A):
    PriceAgree (ActualOldColorPathLiftIso432.refl A) p p:=by
  intro i j q
  rfl

variable {S S':ActualCountableColorPath (SpinSite N) (SpinSite M) Read}
variable {P P' B B':ActualCountableColorPath (SpinSite N) (SpinSite N) Read}
variable {H H':ActualCountableColorPath (SpinSite M) (SpinSite M) Read}
variable {A A' E E':ActualCountableColorPath (SpinCompression N M) (SpinCompression N M) Read}
variable {KT0 KT1:ActualCountableColorPath (SpinSite N⊕SpinSite M) (SpinCompression N M) Read}
variable (uS:ActualOldColorPathLiftIso432 S S')
variable (uP:ActualOldColorPathLiftIso432 P P')(uB:ActualOldColorPathLiftIso432 B B')
variable (uH:ActualOldColorPathLiftIso432 H H')(uA:ActualOldColorPathLiftIso432 A A')
variable (uE:ActualOldColorPathLiftIso432 E E')(uKT:ActualOldColorPathLiftIso432 KT0 KT1)
variable {pS:ActualColorLabelMajorantJan02 S}{qS:ActualColorLabelMajorantJan02 S'}
variable {pP:ActualColorLabelMajorantJan02 P}{qP:ActualColorLabelMajorantJan02 P'}
variable {pB:ActualColorLabelMajorantJan02 B}{qB:ActualColorLabelMajorantJan02 B'}
variable {pH:ActualColorLabelMajorantJan02 H}{qH:ActualColorLabelMajorantJan02 H'}
variable {pA:ActualColorLabelMajorantJan02 A}{qA:ActualColorLabelMajorantJan02 A'}
variable {pE:ActualColorLabelMajorantJan02 E}{qE:ActualColorLabelMajorantJan02 E'}
variable {pKT:ActualColorLabelMajorantJan02 KT0}{qKT:ActualColorLabelMajorantJan02 KT1}
variable (hS:PriceAgree uS pS qS)(hP:PriceAgree uP pP qP)
variable (hB:PriceAgree uB pB qB)(hH:PriceAgree uH pH qH)
variable (hA:PriceAgree uA pA qA)(hE:PriceAgree uE pE qE)(hKT:PriceAgree uKT pKT qKT)

theorem priceAgree_AF (z:ℂ):
    PriceAgree (uS.AF z z) (actualColorAFMajorantJan02 S pS z)
      (actualColorAFMajorantJan02 S' qS z) :=by
  intro i j p
  cases i with
  | inl i=>rfl
  | inr i=>exact congrArg (fun x=>‖Complex.exp (z/2)‖*x) (hS j i.val p)

theorem priceAgree_AG (z:ℂ):
    PriceAgree (uS.AG z z) (actualColorAGMajorantJan02 S pS z)
      (actualColorAGMajorantJan02 S' qS z) :=by
  intro i j p
  cases i with
  | inl i=>exact congrArg (fun x=>‖Complex.exp (z/2)‖*x) (hS i.val j p)
  | inr i=>rfl

theorem priceAgree_stationaryC :
    PriceAgree (uB.stationaryC uP)
      (actualColorStationaryCMajorantJan02 B P pB pP)
      (actualColorStationaryCMajorantJan02 B' P' qB qP) :=
  priceAgree_mul _ uP
    (priceAgree_mul _ uB
      (priceAgree_add _ _ (priceAgree_refl one) (priceAgree_scale uP hP (-1))) hB) hP

theorem priceAgree_gram (z:ℂ):
    PriceAgree (uS.gram uP uB uH z z)
      (actualColorGramMajorantJan02 S H P B pS pP pB pH z)
      (actualColorGramMajorantJan02 S' H' P' B' qS qP qB qH z) :=
  priceAgree_add _ _
    (priceAgree_mul _ _
      (priceAgree_mul _ uP (priceAgree_mul _ uB (priceAgree_AF uS hS z) hB) hP)
      (priceAgree_adj _ (priceAgree_mul _ uB (priceAgree_AF uS hS (star z)) hB)))
    (priceAgree_mul _ _
      (priceAgree_mul _ _ (priceAgree_AG uS hS z)
        (priceAgree_add _ _ (priceAgree_refl one) (priceAgree_scale uH hH (-1))))
      (priceAgree_adj _ (priceAgree_AG uS hS (star z))))

theorem priceAgree_compressionProduct (z ζ:ℂ):
    PriceAgree (uS.compressionProduct uP uB uH uA z z ζ ζ)
      (actualCompressionProductUniversalMajorantJan02 S P B H A pS pP pB pH pA z ζ)
      (actualCompressionProductUniversalMajorantJan02 S' P' B' H' A' qS qP qB qH qA z ζ) :=
  priceAgree_mul _ uA
    (priceAgree_add _ _ (priceAgree_gram uS uP uB uH hS hP hB hH z)
      (priceAgree_scale _ (priceAgree_refl one) (-ζ))) hA

theorem priceAgree_compressionInverse :
    PriceAgree (uA.compressionInverse uE)
      (actualCompressionCountableInverseMajorantJan02 A E pA pE)
      (actualCompressionCountableInverseMajorantJan02 A' E' qA qE) :=
  priceAgree_mul uA _ hA
    (priceAgree_series (fun n=>uE.pow n) _ _ (fun n=>priceAgree_pow uE hE n) (fun _=>1))

theorem priceAgree_KT (z:ℂ):
    PriceAgree (uS.KT uP uB uH uA z z)
      (actualColorKTMajorantJan02 S H P B pS pP pB pH A pA z)
      (actualColorKTMajorantJan02 S' H' P' B' qS qP qB qH A' qA z) :=
  priceAgree_row _ _
    (priceAgree_mul _ uA (priceAgree_mul uP _ hP
      (priceAgree_adj _ (priceAgree_mul _ uB (priceAgree_AF uS hS (star z)) hB))) hA)
    (priceAgree_mul _ uA (priceAgree_mul _ _
      (priceAgree_add _ _ (priceAgree_refl one) (priceAgree_scale uH hH (-1)))
      (priceAgree_adj _ (priceAgree_AG uS hS (star z)))) hA)

theorem priceAgree_particle (z:ℂ):
    PriceAgree (uS.particle uKT z z)
      (actualColorParticleEndMajorantJan02 S KT0 pS pKT z)
      (actualColorParticleEndMajorantJan02 S' KT1 qS qKT z) :=
  priceAgree_mul _ _ (priceAgree_right uKT hKT) (priceAgree_AF uS hS z)

theorem priceAgree_hole (z:ℂ):
    PriceAgree (uS.hole uB uH uKT z z)
      (actualColorHoleEndMajorantJan02 S B H KT0 pS pB pH pKT z)
      (actualColorHoleEndMajorantJan02 S' B' H' KT1 qS qB qH qKT z) :=
  priceAgree_mul _ uH
    (priceAgree_mul _ _ (priceAgree_mul uB _ hB (priceAgree_left uKT hKT))
      (priceAgree_AG uS hS z)) hH

/-- Actual grouped raw/flat two price sum on a commuting shape
square. Both sides use exactly the original raw-to-flat path
matching, not an independent shape of equal cardinality. -/
theorem priceAgree_groupedPairSum {I J:Type}
    {A A' B B':ActualCountableColorPath I J Read}
    (u:ActualOldColorPathLiftIso432 A A')(v:ActualOldColorPathLiftIso432 B B')
    (f:∀i j,A.Path i j≃B.Path i j)(g:∀i j,A'.Path i j≃B'.Path i j)
    {p:ActualColorLabelMajorantJan02 A}{p':ActualColorLabelMajorantJan02 A'}
    {q:ActualColorLabelMajorantJan02 B}{q':ActualColorLabelMajorantJan02 B'}
    (hp:PriceAgree u p p')(hq:PriceAgree v q q')
    (hSq:∀i j x,g i j (u.shape i j x)=v.shape i j (f i j x))
    (i:I)(j:J)(x:A.Path i j):
    p.price i j x+q.price i j (f i j x)=
      p'.price i j (u.shape i j x)+q'.price i j (g i j (u.shape i j x)):=by
  rw [hp i j x,hq i j (f i j x),hSq i j x]

end ActualColorLabelMajorantJan02
end
end Step17Source.Occupied.Marked
