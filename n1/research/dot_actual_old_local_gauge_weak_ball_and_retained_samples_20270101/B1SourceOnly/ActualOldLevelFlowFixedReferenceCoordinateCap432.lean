import ActualOldLevelFlowFixedStampCoeffCost432

/-! Same actual native LevelFlow path with finite coordinate
row price. Uses original LevelFlow.row and path_cons, no
duplicate inverse. Actual Short and Columns give the numerical
inputs; bounded fixed reference interval is required. -/
noncomputable section
open scoped BigOperators
open LatticeGap WeightTurn ReadingFit
namespace LevelFlow
variable {d:ℕ}

def actualOldRowsCoordinateCap432(A:ℝ)(x:Rows Field Unit d):Prop:=
  ∀j:Index Unit d,∀k:Fin (size (field j)),
    ‖(Module.finBasis ℂ (Field (field j))).repr (x j) k‖≤A

def actualOldLayerCoordinateRowCap432(S:Layer Field d)(B:ℝ):Prop:=
  ∀i:Index Unit d,∀k:Fin (size (field i)),
    (∑j:Index Unit d,∑l:Fin (size (field j)),
      ‖(Module.finBasis ℂ (Field (field i))).repr
        (LevelFlow.coeff S.tests S.incoming S.ratio i j
          (Module.finBasis ℂ (Field (field j)) l)) k‖)≤B

theorem actualOldLayerCoordinateCap432(S:Layer Field d)(B A:ℝ)(hB:0≤B)(hA:0≤A)
    (hRow:actualOldLayerCoordinateRowCap432 S B)(x:Rows Field Unit d)
    (hx:actualOldRowsCoordinateCap432 A x):
    actualOldRowsCoordinateCap432 (B*A) (S.matrix Unit x):=by
  intro i k
  change ‖(Module.finBasis ℂ (Field (field i))).repr
    (step S.tests S.incoming S.ratio Unit d x i) k‖≤_
  rw [row]
  let co:= (Module.finBasis ℂ (Field (field i))).coord k
  change ‖co (∑j:Index Unit d,LevelFlow.coeff S.tests S.incoming S.ratio i j (x j))‖≤_
  rw [map_sum]
  calc
    _≤∑j:Index Unit d,‖co (LevelFlow.coeff S.tests S.incoming S.ratio i j (x j))‖:=
      norm_sum_le _ _
    _≤∑j:Index Unit d, A*∑l:Fin (size (field j)),
      ‖co (LevelFlow.coeff S.tests S.incoming S.ratio i j
        (Module.finBasis ℂ (Field (field j)) l))‖:=by
      apply Finset.sum_le_sum
      intro j hj
      rw [←(Module.finBasis ℂ (Field (field j))).sum_repr (x j)]
      simp only [map_sum,map_smul,smul_eq_mul]
      rw [Finset.mul_sum]
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro l hl
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hx j l) (norm_nonneg _)
    _≤_:=by
      rw [←Finset.mul_sum,mul_comm B A]
      exact mul_le_mul_of_nonneg_left (hRow i k) hA

theorem actualOldPathCoordinateCap432(R:List (Layer Field d))(B A:ℝ)(hB:1≤B)(hA:0≤A)
    (hRow:∀S∈R,actualOldLayerCoordinateRowCap432 S B)
    (x:Rows Field Unit d)(hx:actualOldRowsCoordinateCap432 A x):
    actualOldRowsCoordinateCap432 (B^R.length*A) (path Unit R x):=by
  induction R with
  | nil=>simpa [path] using hx
  | cons S R ih=>
    rw [path_cons]
    simp only [List.length_cons,pow_succ]
    rw [show B^R.length*B*A=B*(B^R.length*A) by ring]
    apply actualOldLayerCoordinateCap432 S B _ (zero_le_one.trans hB) (by positivity)
      (hRow S (by simp))
    exact ih (fun U hU=>hRow U (by simp [hU]))

/-- Exactly same native computed reference coordinate on pure
input, with actual fixed short starting e and literal downward
route. No inverse of a bound on forward columns. -/
theorem actualOldChartCoordinateCap432(C:Chart d)(v:Label)(hv:PureWeight d v)
    (A B S:ℝ)(m:ℕ)(hA:0≤A)(hB:1≤B)(hS:0≤S)
    (hInit:actualOldRowsCoordinateCap432 A (asRows d (C.initial.e d v)))
    (hRow:∀U∈C.route,actualOldLayerCoordinateRowCap432 U B)
    (hLength:C.route.length≤m)
    (hUnits:‖(C.reference^4)⁻¹*(stretch C.route)^4‖≤S):
    actualOldRowsCoordinateCap432 (S*B^m*A) (C.coefficients v):=by
  have hp:=actualOldPathCoordinateCap432 C.route B A hB hA hRow _ hInit
  intro j k
  change ‖(Module.finBasis ℂ (Field (field j))).repr
    (atReference C.route C.reference Unit
      (C.initial.E C.unit (anchor d v)) j) k‖≤_
  rw [C.initial.pure C.unit hv,conversion,return_eq,smul_smul,Pi.smul_apply,map_smul]
  rw [norm_smul]
  calc
    _≤S*(B^C.route.length*A):=mul_le_mul hUnits (hp j k) (norm_nonneg _) hS
    _≤_:=by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB hLength) hA) hS

end LevelFlow
