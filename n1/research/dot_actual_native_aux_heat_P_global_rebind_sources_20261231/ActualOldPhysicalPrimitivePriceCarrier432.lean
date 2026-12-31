import ActualOldPhysicalAssignmentPullReadEq432

/-! Positive common chart price on the true actual resolved physical
path labels. Coefficients are proof-only positive carriers of the
weighted primitive sup price, never used in a physical read.
The actual original O/C constructions will propagate these labels,
including both same-side continuation orientations. -/
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948 OriginalActualThreeListPhysicalPaths851
open OriginalActualThreeListOpenPairPaths851 OriginalOffcapInheritedThreeListPair948
open scoped BigOperators Matrix
noncomputable section
variable {I J K Read:Type}

def actualOldPriceCarrier432 (A:PathMatrix I J)
    (p:∀i j,A.Path i j→ℝ):PathMatrix I J where
  Path:=A.Path
  finite:=A.finite
  coef i j t:=p i j t
  weight _ _ _:=1
  weight_nonneg _ _ _:=zero_le_one

theorem actualOldPriceCarrier_absPrice432 (A:PathMatrix I J)
    (p:∀i j,A.Path i j→ℝ)(hp:∀i j t,0≤p i j t)(i:I)(j:J):
    absPrice (actualOldPriceCarrier432 A p) i j=
      @Finset.sum (A.Path i j) ℝ _ (@Finset.univ _ (A.finite i j)) (p i j):=by
  unfold absPrice actualOldPriceCarrier432
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp _ _ _),mul_one]

/-- Same actual structural shape as the old-to-current physical
read relation. Carrier is positive in absolute price, with unit
path weight because p already includes original connected weight.
No equality between physical and proof-only carrier coefficients. -/
structure ActualOldPathCarrierBound432 (C A:PathMatrix I J) where
  shape:∀i j,C.Path i j≃A.Path i j
  bound:∀i j p,‖A.coef i j (shape i j p)‖≤‖C.coef i j p‖
  weightedBound:∀i j p,‖A.coef i j (shape i j p)‖*A.weight i j (shape i j p)≤‖C.coef i j p‖
  unitWeight:∀i j p,C.weight i j p=1

/-- Exact primitive weighted bound, same actual word shape and
weight from the genuine old/current read relation. Since the
original positive path weight≥1, both raw and weighted cap hold. -/
def actualOldPrimitiveWeightedPriceBound432
    {A B:PathMatrix I J}{ra:ActualPathReadRegistry432 A Read}
    {rb:ActualPathReadRegistry432 B Read}{agree:Read→Prop}
    (h:ActualFinitePathReadAgreement432 ra rb agree)
    (p:∀i j,A.Path i j→ℝ)(hp:∀i j q,0≤p i j q)
    (hw:∀i j q,1≤A.weight i j q)
    (hco:∀i j q,‖B.coef i j (h.shape i j q)‖*A.weight i j q≤p i j q):
    ActualOldPathCarrierBound432 (actualOldPriceCarrier432 A p) B where
  shape:=h.shape
  bound i j q:=by
    have hb:‖B.coef i j (h.shape i j q)‖≤p i j q:=
      (le_mul_of_one_le_right (norm_nonneg _) (hw i j q)).trans (hco i j q)
    simpa [actualOldPriceCarrier432,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp i j q)] using hb
  weightedBound i j q:=by
    rw [←h.weight i j q]
    simpa [actualOldPriceCarrier432,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp i j q)] using hco i j q
  unitWeight _ _ _:=rfl

namespace ActualOldPathCarrierBound432

def mul [Fintype J]{A A':PathMatrix I J}{B B':PathMatrix J K}
    (ha:ActualOldPathCarrierBound432 A A')(hb:ActualOldPathCarrierBound432 B B'):
    ActualOldPathCarrierBound432 (mulPath A B) (mulPath A' B') where
  shape i k:=Equiv.sigmaCongrRight (fun j=>Equiv.prodCongr (ha.shape i j) (hb.shape j k))
  bound i k p:=by
    change ‖A'.coef i p.1 (ha.shape i p.1 p.2.1)*
      B'.coef p.1 k (hb.shape p.1 k p.2.2)‖≤‖A.coef i p.1 p.2.1*B.coef p.1 k p.2.2‖
    rw [norm_mul,norm_mul]
    exact mul_le_mul (ha.bound _ _ _) (hb.bound _ _ _) (norm_nonneg _) (norm_nonneg _)
  weightedBound i k p:=by
    change ‖A'.coef i p.1 (ha.shape i p.1 p.2.1)*
      B'.coef p.1 k (hb.shape p.1 k p.2.2)‖*
        (A'.weight i p.1 (ha.shape i p.1 p.2.1)*
         B'.weight p.1 k (hb.shape p.1 k p.2.2))≤‖A.coef i p.1 p.2.1*B.coef p.1 k p.2.2‖
    rw [norm_mul,norm_mul]
    calc
      _=(‖A'.coef i p.1 (ha.shape i p.1 p.2.1)‖*A'.weight i p.1 (ha.shape i p.1 p.2.1))*
        (‖B'.coef p.1 k (hb.shape p.1 k p.2.2)‖*B'.weight p.1 k (hb.shape p.1 k p.2.2)):=by ring
      _≤_:=mul_le_mul (ha.weightedBound _ _ _) (hb.weightedBound _ _ _)
        (mul_nonneg (norm_nonneg _) (B'.weight_nonneg _ _ _)) (norm_nonneg _)
  unitWeight i k p:=by simp [mulPath,ha.unitWeight,hb.unitWeight]

def transpose {A B:PathMatrix I J}(h:ActualOldPathCarrierBound432 A B):
    ActualOldPathCarrierBound432 (transposePath A) (transposePath B) where
  shape j i:=h.shape i j
  bound j i p:=h.bound i j p
  weightedBound j i p:=h.weightedBound i j p
  unitWeight j i p:=h.unitWeight i j p

def adj {A B:PathMatrix I J}(h:ActualOldPathCarrierBound432 A B):
    ActualOldPathCarrierBound432 (adjPath A) (adjPath B) where
  shape j i:=h.shape i j
  bound j i p:=by simpa [adjPath,norm_star] using h.bound i j p
  weightedBound j i p:=by simpa [adjPath,norm_star] using h.weightedBound i j p
  unitWeight j i p:=h.unitWeight i j p

def add {A A' B B':PathMatrix I J}
    (ha:ActualOldPathCarrierBound432 A A')(hb:ActualOldPathCarrierBound432 B B'):
    ActualOldPathCarrierBound432 (addPath A B) (addPath A' B') where
  shape i j:=Equiv.sumCongr (ha.shape i j) (hb.shape i j)
  bound i j p:=by cases p with
    | inl p=>exact ha.bound i j p
    | inr p=>exact hb.bound i j p
  weightedBound i j p:=by cases p with
    | inl p=>exact ha.weightedBound i j p
    | inr p=>exact hb.weightedBound i j p
  unitWeight i j p:=by cases p with
    | inl p=>exact ha.unitWeight i j p
    | inr p=>exact hb.unitWeight i j p

def scale (c:ℂ){A B:PathMatrix I J}(h:ActualOldPathCarrierBound432 A B):
    ActualOldPathCarrierBound432 (scalePath c A) (scalePath c B) where
  shape:=h.shape
  bound i j p:=by
    simp only [scalePath,norm_mul]
    exact mul_le_mul_of_nonneg_left (h.bound i j p) (norm_nonneg _)
  weightedBound i j p:=by
    simp only [scalePath,norm_mul]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.weightedBound i j p) (norm_nonneg _)
  unitWeight:=h.unitWeight

def col {A A':PathMatrix I J}{B B':PathMatrix I K}
    (ha:ActualOldPathCarrierBound432 A A')(hb:ActualOldPathCarrierBound432 B B'):
    ActualOldPathCarrierBound432 (colPath A B) (colPath A' B') where
  shape i j:=by cases j with
    | inl j=>exact ha.shape i j
    | inr j=>exact hb.shape i j
  bound i j p:=by cases j with
    | inl j=>exact ha.bound i j p
    | inr j=>exact hb.bound i j p
  weightedBound i j p:=by cases j with
    | inl j=>exact ha.weightedBound i j p
    | inr j=>exact hb.weightedBound i j p
  unitWeight i j p:=by cases j with
    | inl j=>exact ha.unitWeight i j p
    | inr j=>exact hb.unitWeight i j p

def row {A A':PathMatrix J I}{B B':PathMatrix K I}
    (ha:ActualOldPathCarrierBound432 A A')(hb:ActualOldPathCarrierBound432 B B'):
    ActualOldPathCarrierBound432 (rowPath A B) (rowPath A' B'):=
  (ha.transpose.col hb.transpose).transpose

def anti {A B:PathMatrix I I}(h:ActualOldPathCarrierBound432 A B):
    ActualOldPathCarrierBound432 (antiPath A) (antiPath B):=
  (h.scale (1/2)).add (h.transpose.scale (-1/2))

def continued (side:I→ActualList){A B:PathMatrix I I}
    (h:ActualOldPathCarrierBound432 A B):
    ActualOldPathCarrierBound432 (continuedPath side A) (continuedPath side B):=by
  classical
  let key:=fun i j=>by
    show (continuedPath side A).Path i j≃(continuedPath side B).Path i j
    by_cases hs:side i=side j
    · simpa [continuedPath,chooseSource,hs] using h.anti.shape i j
    · simpa [continuedPath,chooseSource,hs] using h.shape i j
  exact {
    shape:=key
    bound:=by
      intro i j p
      by_cases hs:side i=side j
      · simpa [key,continuedPath,chooseSource,hs] using h.anti.bound i j p
      · simpa [key,continuedPath,chooseSource,hs] using h.bound i j p
    weightedBound:=by
      intro i j p
      by_cases hs:side i=side j
      · simpa [key,continuedPath,chooseSource,hs] using h.anti.weightedBound i j p
      · simpa [key,continuedPath,chooseSource,hs] using h.weightedBound i j p
    unitWeight:=by
      intro i j p
      by_cases hs:side i=side j
      · simpa [continuedPath,chooseSource,hs] using h.anti.unitWeight i j p
      · simpa [continuedPath,chooseSource,hs] using h.unitWeight i j p }

def zero:ActualOldPathCarrierBound432 (zeroPath:PathMatrix I J) zeroPath where
  shape _ _:=Equiv.refl _
  bound _ _ p:=PEmpty.elim p
  weightedBound _ _ p:=PEmpty.elim p
  unitWeight _ _ p:=PEmpty.elim p

def one [Fintype I][DecidableEq I]:
    ActualOldPathCarrierBound432 (unitPath:PathMatrix I I) unitPath where
  shape _ _:=Equiv.refl _
  bound _ _ _:=le_rfl
  weightedBound _ _ _:=by simp [unitPath]
  unitWeight _ _ _:=rfl

end ActualOldPathCarrierBound432

end
end Step17Source.Occupied.Marked
