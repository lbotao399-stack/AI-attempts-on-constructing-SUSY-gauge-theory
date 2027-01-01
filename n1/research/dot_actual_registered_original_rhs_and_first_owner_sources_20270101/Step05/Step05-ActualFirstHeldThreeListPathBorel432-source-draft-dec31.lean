import Step05ActualFirstHeldPathBorelAlgebra432
import OriginalActualCompleteContinuedPath948

/-! Actual three-list open and pair Borel path families. Disjoint
creation/removal, raw/inherited/comparison and same-side continuation
keep original dependent path labels and signs. -/
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948 OriginalActualThreeListPhysicalPaths851
  OriginalActualThreeListArgumentMatrices948 OriginalActualThreeListOpenPairPaths851
  OriginalOffcapInheritedThreeListPair948 MeasureTheory
noncomputable section
variable {Z:Type*}[MeasurableSpace Z] {I J:Type*}

def actualHeldPathScale432 (a:ℂ)(A:ActualHeldPathFamily Z I J):ActualHeldPathFamily Z I J where
  shape:=scalePath a A.shape
  coeff z i j p:=a*A.coeff z i j p

theorem actualHeldPathScaleAt432 (a:ℂ)(A:ActualHeldPathFamily Z I J)(z:Z):
    (actualHeldPathScale432 a A).at z=scalePath a (A.at z):=rfl

theorem actualHeldPathScaleBorel432 (a:ℂ)(A:ActualHeldPathFamily Z I J)
    (hA:actualHeldPathBorel432 A):actualHeldPathBorel432 (actualHeldPathScale432 a A):=by
  intro i j p
  exact measurable_const.mul (hA i j p)

def actualHeldPathAnti432 (A:ActualHeldPathFamily Z I I):ActualHeldPathFamily Z I I:=
  actualHeldPathAdd432 (actualHeldPathScale432 (1/2) A)
    (actualHeldPathScale432 (-1/2) (actualHeldPathTranspose432 A))

theorem actualHeldPathAntiAt432 (A:ActualHeldPathFamily Z I I)(z:Z):
    (actualHeldPathAnti432 A).at z=antiPath (A.at z):=rfl

theorem actualHeldPathAntiBorel432 (A:ActualHeldPathFamily Z I I)
    (hA:actualHeldPathBorel432 A):actualHeldPathBorel432 (actualHeldPathAnti432 A):=
  actualHeldPathAddBorel432 _ _ (actualHeldPathScaleBorel432 _ _ hA)
    (actualHeldPathScaleBorel432 _ _ (actualHeldPathTransposeBorel432 _ hA))

def actualHeldPathContinued432 (side:I→ActualList)(A:ActualHeldPathFamily Z I I):
    ActualHeldPathFamily Z I I where
  shape:=continuedPath side A.shape
  coeff z i j p:=by
    classical
    by_cases hs:side i=side j
    · exact (actualHeldPathAnti432 A).coeff z i j (by simpa [continuedPath,chooseSource,hs,
          actualHeldPathAnti432,actualHeldPathAdd432,actualHeldPathScale432,actualHeldPathTranspose432,antiPath] using p)
    · exact A.coeff z i j (by simpa [continuedPath,chooseSource,hs] using p)

/-- Exact per-dependent-key evaluation, with fixed branch type. The
same-side identity uses the actual ±1/2 antiPath, mixed the actual
ordered path. There is no equality inferred from a signed sum. -/
theorem actualHeldPathContinuedSameSideCoeff432
    (side:I→ActualList)(A:ActualHeldPathFamily Z I I)(z:Z)(i j:I)
    (hs:side i=side j)(p:(actualHeldPathContinued432 side A).shape.Path i j):
    (actualHeldPathContinued432 side A).coeff z i j p=
      (actualHeldPathAnti432 A).coeff z i j
        (by simpa [actualHeldPathContinued432,continuedPath,chooseSource,hs,
          actualHeldPathAnti432,actualHeldPathAdd432,actualHeldPathScale432,actualHeldPathTranspose432,antiPath] using p):=by
  simp [actualHeldPathContinued432,hs]

theorem actualHeldPathContinuedMixedCoeff432
    (side:I→ActualList)(A:ActualHeldPathFamily Z I I)(z:Z)(i j:I)
    (hs:side i≠side j)(p:(actualHeldPathContinued432 side A).shape.Path i j):
    (actualHeldPathContinued432 side A).coeff z i j p=
      A.coeff z i j (by simpa [actualHeldPathContinued432,continuedPath,chooseSource,hs] using p):=by
  simp [actualHeldPathContinued432,hs]

theorem actualHeldPathContinuedBorel432 (side:I→ActualList)(A:ActualHeldPathFamily Z I I)
    (hA:actualHeldPathBorel432 A):actualHeldPathBorel432 (actualHeldPathContinued432 side A):=by
  classical
  intro i j p
  by_cases hs:side i=side j
  · simpa [actualHeldPathContinued432,hs] using
      actualHeldPathAntiBorel432 A hA i j (by simpa [continuedPath,chooseSource,hs,
        actualHeldPathAnti432,actualHeldPathAdd432,actualHeldPathScale432,actualHeldPathTranspose432,antiPath] using p)
  · simpa [actualHeldPathContinued432,hs] using hA i j
      (by simpa [continuedPath,chooseSource,hs] using p)

/-- True dependent Path label equivalence at one entry, not a
reconstruction from numerical signed values. -/
def actualHeldContinuedPathLabelEquiv432 (side:I→ActualList)(A:ActualHeldPathFamily Z I I)
    (z:Z)(i j:I):
    (actualHeldPathContinued432 side A).shape.Path i j ≃ (continuedPath side (A.at z)).Path i j:=by
  classical
  apply Equiv.cast
  by_cases hs:side i=side j
  · simp [actualHeldPathContinued432,continuedPath,chooseSource,hs,antiPath,addPath,scalePath,transposePath,ActualHeldPathFamily.at]
  · simp [actualHeldPathContinued432,continuedPath,chooseSource,hs,ActualHeldPathFamily.at]

theorem actualHeldContinuedPathLabelCoeff432 (side:I→ActualList)(A:ActualHeldPathFamily Z I I)
    (z:Z)(i j:I)(p:(actualHeldPathContinued432 side A).shape.Path i j):
    (actualHeldPathContinued432 side A).coeff z i j p=
      (continuedPath side (A.at z)).coef i j (actualHeldContinuedPathLabelEquiv432 side A z i j p):=by
  classical
  by_cases hs:side i=side j
  · simp [actualHeldContinuedPathLabelEquiv432,actualHeldPathContinued432,continuedPath,chooseSource,
      hs,actualHeldPathAnti432,actualHeldPathAdd432,actualHeldPathScale432,actualHeldPathTranspose432,
      antiPath,addPath,scalePath,transposePath,ActualHeldPathFamily.at]
  · simp [actualHeldContinuedPathLabelEquiv432,actualHeldPathContinued432,continuedPath,chooseSource,
      hs,ActualHeldPathFamily.at]

theorem actualHeldContinuedPathLabelWeight432 (side:I→ActualList)(A:ActualHeldPathFamily Z I I)
    (z:Z)(i j:I)(p:(actualHeldPathContinued432 side A).shape.Path i j):
    (actualHeldPathContinued432 side A).shape.weight i j p=
      (continuedPath side (A.at z)).weight i j
        (actualHeldContinuedPathLabelEquiv432 side A z i j p):=by
  classical
  by_cases hs:side i=side j
  · simp [actualHeldContinuedPathLabelEquiv432,actualHeldPathContinued432,continuedPath,chooseSource,
      hs,antiPath,addPath,scalePath,transposePath,ActualHeldPathFamily.at]
  · simp [actualHeldContinuedPathLabelEquiv432,actualHeldPathContinued432,continuedPath,chooseSource,
      hs,ActualHeldPathFamily.at]

theorem actualHeldContinuedPathSigned432 (side:I→ActualList)(A:ActualHeldPathFamily Z I I)(z:Z):
    signed ((actualHeldPathContinued432 side A).at z)=signed (continuedPath side (A.at z)):=by
  ext i j
  unfold signed
  apply Fintype.sum_equiv (actualHeldContinuedPathLabelEquiv432 side A z i j)
  intro p
  exact actualHeldContinuedPathLabelCoeff432 side A z i j p

variable {f c:Type*}[Fintype f][Fintype c][DecidableEq f]

def actualHeldCreationPath432 (Pplus J Pc:ActualHeldPathFamily Z f f):
    ActualHeldPathFamily Z f (ActualSlots f):=
  actualHeldPathCol432 (actualHeldPathTranspose432 (actualHeldPathMul432 Pplus J))
    (actualHeldPathCol432 (actualHeldPathCol432 Pc (actualHeldPathConst432 zeroPath))
      (actualHeldPathCol432 (actualHeldPathConst432 unitPath) (actualHeldPathConst432 zeroPath)))

theorem actualHeldCreationPathAt432 (Pplus J Pc:ActualHeldPathFamily Z f f)(z:Z):
    (actualHeldCreationPath432 Pplus J Pc).at z=actualCreationPath (Pplus.at z) (J.at z) (Pc.at z):=by
  simp only [actualHeldCreationPath432,actualHeldPathColAt432,actualHeldPathTransposeAt432,
    actualHeldPathMulAt432,actualHeldPathConstAt432,actualCreationPath]

theorem actualHeldCreationPathBorel432 (Pplus J Pc:ActualHeldPathFamily Z f f)
    (hp:actualHeldPathBorel432 Pplus)(hj:actualHeldPathBorel432 J)(hc:actualHeldPathBorel432 Pc):
    actualHeldPathBorel432 (actualHeldCreationPath432 Pplus J Pc):=
  actualHeldPathColBorel432 _ _ (actualHeldPathTransposeBorel432 _
    (actualHeldPathMulBorel432 _ _ hp hj)) (actualHeldPathColBorel432 _ _
    (actualHeldPathColBorel432 _ _ hc (actualHeldPathConstBorel432 _))
    (actualHeldPathColBorel432 _ _ (actualHeldPathConstBorel432 _) (actualHeldPathConstBorel432 _)))

def actualHeldRemovalPath432 (Pminus P:ActualHeldPathFamily Z f f):
    ActualHeldPathFamily Z (ActualSlots f) f:=
  actualHeldPathRow432 Pminus (actualHeldPathRow432
    (actualHeldPathRow432 (actualHeldPathConst432 zeroPath) (actualHeldPathAdj432 P))
    (actualHeldPathRow432 (actualHeldPathConst432 zeroPath) (actualHeldPathConst432 unitPath)))

theorem actualHeldRemovalPathAt432 (Pminus P:ActualHeldPathFamily Z f f)(z:Z):
    (actualHeldRemovalPath432 Pminus P).at z=actualRemovalPath (Pminus.at z) (P.at z):=by
  simp only [actualHeldRemovalPath432,actualHeldPathRowAt432,actualHeldPathAdjAt432,
    actualHeldPathConstAt432,actualRemovalPath]

theorem actualHeldRemovalPathBorel432 (Pminus P:ActualHeldPathFamily Z f f)
    (hm:actualHeldPathBorel432 Pminus)(hp:actualHeldPathBorel432 P):
    actualHeldPathBorel432 (actualHeldRemovalPath432 Pminus P):=
  actualHeldPathRowBorel432 _ _ hm (actualHeldPathRowBorel432 _ _
    (actualHeldPathRowBorel432 _ _ (actualHeldPathConstBorel432 _)
      (actualHeldPathAdjBorel432 _ hp))
    (actualHeldPathRowBorel432 _ _ (actualHeldPathConstBorel432 _) (actualHeldPathConstBorel432 _)))

def actualHeldOpenPath432 (Pplus J Pc Pminus P:ActualHeldPathFamily Z f f)
    (Ep:ActualHeldPathFamily Z c f)(Eh:ActualHeldPathFamily Z f c):
    ActualHeldPathFamily Z (ActualSlots f) (SignedSlot c):=
  actualHeldPathCol432 (actualHeldPathTranspose432 (actualHeldPathMul432 Ep
      (actualHeldCreationPath432 Pplus J Pc))) (actualHeldPathMul432 (actualHeldRemovalPath432 Pminus P) Eh)

theorem actualHeldOpenPathAt432 (Pplus J Pc Pminus P:ActualHeldPathFamily Z f f)
    (Ep:ActualHeldPathFamily Z c f)(Eh:ActualHeldPathFamily Z f c)(z:Z):
    (actualHeldOpenPath432 Pplus J Pc Pminus P Ep Eh).at z=
      actualOpenPath (Pplus.at z) (J.at z) (Pc.at z) (Pminus.at z) (P.at z) (Ep.at z) (Eh.at z):=by
  simp only [actualHeldOpenPath432,actualHeldPathColAt432,actualHeldPathTransposeAt432,
    actualHeldPathMulAt432,actualHeldCreationPathAt432,actualHeldRemovalPathAt432,actualOpenPath]

theorem actualHeldOpenPathBorel432 (Pplus J Pc Pminus P:ActualHeldPathFamily Z f f)
    (Ep:ActualHeldPathFamily Z c f)(Eh:ActualHeldPathFamily Z f c)
    (hpp:actualHeldPathBorel432 Pplus)(hj:actualHeldPathBorel432 J)(hpc:actualHeldPathBorel432 Pc)
    (hpm:actualHeldPathBorel432 Pminus)(hp:actualHeldPathBorel432 P)
    (he:actualHeldPathBorel432 Ep)(hh:actualHeldPathBorel432 Eh):
    actualHeldPathBorel432 (actualHeldOpenPath432 Pplus J Pc Pminus P Ep Eh):=
  actualHeldPathColBorel432 _ _ (actualHeldPathTransposeBorel432 _ (actualHeldPathMulBorel432 _ _ he
    (actualHeldCreationPathBorel432 _ _ _ hpp hj hpc)))
    (actualHeldPathMulBorel432 _ _ (actualHeldRemovalPathBorel432 _ _ hpm hp) hh)

def actualHeldOrderedPairPath432 (Pplus J Pc Pminus P M Mc:ActualHeldPathFamily Z f f):
    ActualHeldPathFamily Z (ActualSlots f) (ActualSlots f):=
  let Y:=actualHeldRemovalPath432 Pminus P
  let X:=actualHeldCreationPath432 Pplus J Pc
  actualHeldPathAdd432 (actualHeldPathTranspose432 (actualHeldPathMul432 (actualHeldPathMul432 Y M) X))
      (actualHeldPathMul432 (actualHeldPathMul432 Y Mc) X)

theorem actualHeldOrderedPairPathAt432 (Pplus J Pc Pminus P M Mc:ActualHeldPathFamily Z f f)(z:Z):
    (actualHeldOrderedPairPath432 Pplus J Pc Pminus P M Mc).at z=
      orderedPath (actualRemovalPath (Pminus.at z) (P.at z)) (M.at z) (Mc.at z)
        (actualCreationPath (Pplus.at z) (J.at z) (Pc.at z)):=by
  simp only [actualHeldOrderedPairPath432,actualHeldPathAddAt432,actualHeldPathTransposeAt432,
    actualHeldPathMulAt432,actualHeldCreationPathAt432,actualHeldRemovalPathAt432,orderedPath]

theorem actualHeldOrderedPairPathBorel432 (Pplus J Pc Pminus P M Mc:ActualHeldPathFamily Z f f)
    (hpp:actualHeldPathBorel432 Pplus)(hj:actualHeldPathBorel432 J)(hpc:actualHeldPathBorel432 Pc)
    (hpm:actualHeldPathBorel432 Pminus)(hp:actualHeldPathBorel432 P)
    (hm:actualHeldPathBorel432 M)(hmc:actualHeldPathBorel432 Mc):
    actualHeldPathBorel432 (actualHeldOrderedPairPath432 Pplus J Pc Pminus P M Mc):=by
  unfold actualHeldOrderedPairPath432
  have hX:=actualHeldCreationPathBorel432 Pplus J Pc hpp hj hpc
  have hY:=actualHeldRemovalPathBorel432 Pminus P hpm hp
  exact actualHeldPathAddBorel432 _ _
    (actualHeldPathTransposeBorel432 _
      (actualHeldPathMulBorel432 _ _ (actualHeldPathMulBorel432 _ _ hY hm) hX))
    (actualHeldPathMulBorel432 _ _ (actualHeldPathMulBorel432 _ _ hY hmc) hX)

def actualHeldContinuedPairPath432 (Pplus J Pc Pminus P M Mc:ActualHeldPathFamily Z f f):
    ActualHeldPathFamily Z (ActualSlots f) (ActualSlots f):=
  actualHeldPathContinued432 actualSide (actualHeldOrderedPairPath432 Pplus J Pc Pminus P M Mc)

theorem actualHeldContinuedPairPathSigned432 (Pplus J Pc Pminus P M Mc:ActualHeldPathFamily Z f f)(z:Z):
    signed ((actualHeldContinuedPairPath432 Pplus J Pc Pminus P M Mc).at z)=
      signed (actualContinuedPairPath (Pplus.at z) (J.at z) (Pc.at z) (Pminus.at z) (P.at z) (M.at z) (Mc.at z)):=by
  unfold actualHeldContinuedPairPath432
  rw [actualHeldContinuedPathSigned432,actualHeldOrderedPairPathAt432]
  rfl

theorem actualHeldContinuedPairPathBorel432 (Pplus J Pc Pminus P M Mc:ActualHeldPathFamily Z f f)
    (hpp:actualHeldPathBorel432 Pplus)(hj:actualHeldPathBorel432 J)(hpc:actualHeldPathBorel432 Pc)
    (hpm:actualHeldPathBorel432 Pminus)(hp:actualHeldPathBorel432 P)
    (hm:actualHeldPathBorel432 M)(hmc:actualHeldPathBorel432 Mc):
    actualHeldPathBorel432 (actualHeldContinuedPairPath432 Pplus J Pc Pminus P M Mc):=
  actualHeldPathContinuedBorel432 _ _ (actualHeldOrderedPairPathBorel432 _ _ _ _ _ _ _ hpp hj hpc hpm hp hm hmc)
end
end Step17Source.Occupied.Marked
