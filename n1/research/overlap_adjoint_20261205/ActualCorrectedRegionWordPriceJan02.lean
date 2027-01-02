import ActualCorrectedFiniteRegionWordsJan02
import ActualOldDuhamelMonomialSimplexBorel432

/-! Source-only exact per-label price for the actual selected
newest/older sign and graph word. Inputs are genuine per-path
coefficient bounds (unweighted for the raw word price; the
same formula supports a weighted labelled majorant). No
master-field coefficient and no arbitrary per-word price. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open scoped Matrix BigOperators

section ExactTime
variable {F : Type} [Fintype F][DecidableEq F]
variable (A1 A0 : PathMatrix F F)
variable (shape : ∀i j,A1.Path i j≃A0.Path i j)
variable (J : Matrix F F ℂ)

theorem actualBareAdTimeMonomialJan02 (out input : SignedSlot F)
    (p : ActualOldSameBareAdExpPath432 A1) (t : ℝ) :
    actualOldSameBareAdExpCoeff432 J out input p t =
      actualOldSameBareAdExpCoeff432 J out input p 1 * (t:ℂ)^p.degree := by
  unfold actualOldSameBareAdExpCoeff432
  split <;> simp_all <;> ring

theorem actualNumberAdTimeMonomialJan02 (out input : SignedSlot F)
    (p : ActualOldNumberAdExpPath432 A1) (t : ℝ) :
    actualOldNumberAdExpCoeff432 out input p t =
      actualOldNumberAdExpCoeff432 out input p 1 * (t:ℂ)^p.degree := by
  unfold actualOldNumberAdExpCoeff432
  split <;> simp_all <;> ring

def actualBareDuhamelDegreeJan02 (p : ActualOldSameBareDuhamelPath432 A1) : ℕ :=
  p.adL.degree+p.adR.degree

def actualNumberDuhamelDegreeJan02 (p : ActualOldNumberDuhamelPath432 A1) : ℕ :=
  p.adL.degree+p.adR.degree

theorem actualBareDuhamelTimeMonomialJan02 (p : ActualOldSameBareDuhamelPath432 A1) (t : ℝ) :
    actualOldSameBareDuhamelCoeff432 A1 A0 shape J p t =
      actualOldSameBareDuhamelCoeff432 A1 A0 shape J p 1 *
        (t:ℂ)^(actualBareDuhamelDegreeJan02 A1 p) := by
  unfold actualOldSameBareDuhamelCoeff432 actualBareDuhamelDegreeJan02
  rw [actualBareAdTimeMonomialJan02 A1 J _ _ _ t,
      actualBareAdTimeMonomialJan02 A1 J _ _ _ t,pow_add]
  ring

theorem actualNumberDuhamelTimeMonomialJan02 (p : ActualOldNumberDuhamelPath432 A1) (t : ℝ) :
    actualOldNumberDuhamelCoeff432 shape p t =
      actualOldNumberDuhamelCoeff432 shape p 1 *
        (t:ℂ)^(actualNumberDuhamelDegreeJan02 A1 p) := by
  unfold actualOldNumberDuhamelCoeff432 actualNumberDuhamelDegreeJan02
  rw [actualNumberAdTimeMonomialJan02 A1 _ _ _ t,
      actualNumberAdTimeMonomialJan02 A1 _ _ _ t,pow_add]
  ring

/-- Exact original simplex evaluation before absolute. The native
fixed ordered degrees retain the literal suffix denominator. -/
theorem actualBareRegionalSimplexExactJan02 (p : List (ActualOldSameBareDuhamelPath432 A1)) :
    actualRotationSimplex (p.map (actualOldSameBareDuhamelCoeff432 A1 A0 shape J)) 1 =
      actualOldDuhamelMonomialSimplex432
        (p.map (fun q=>(actualBareDuhamelDegreeJan02 A1 q,
          actualOldSameBareDuhamelCoeff432 A1 A0 shape J q 1))) 1 := by
  rw [←actualOldDuhamelMonomialSimplex_eq432]
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro a ha
  funext t
  exact actualBareDuhamelTimeMonomialJan02 A1 A0 shape J a t

theorem actualNumberRegionalSimplexExactJan02 (p : List (ActualOldNumberDuhamelPath432 A1)) :
    actualRotationSimplex (p.map (actualOldNumberDuhamelCoeff432 shape)) 1 =
      actualOldDuhamelMonomialSimplex432
        (p.map (fun q=>(actualNumberDuhamelDegreeJan02 A1 q,
          actualOldNumberDuhamelCoeff432 shape q 1))) 1 := by
  rw [←actualOldDuhamelMonomialSimplex_eq432]
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro a ha
  funext t
  exact actualNumberDuhamelTimeMonomialJan02 A1 A0 shape a t
end ExactTime

section Price
variable {F Read : Type} [Fintype F][DecidableEq F][LinearOrder F]
variable (A : PathMatrix F F)
variable (J : Matrix F F ℂ)
abbrev ActualOriginalPathPriceJan02 (A : PathMatrix F F) := ∀i j,A.Path i j→ℝ

def actualBareQuadPriceJan02 (price : ActualOriginalPathPriceJan02 A)
    (q : ActualOldSameBareQuadPath432 A) : ℝ :=
  ‖(Real.pi:ℂ)/4‖ * price q.term.2.1 q.mid q.path * ‖J q.mid q.term.2.2‖

def actualNumberQuadPriceJan02 (price : ActualOriginalPathPriceJan02 A)
    (q : ActualOldNumberQuadPath432 A) : ℝ :=
  price q.create q.remove q.path

theorem actualBareQuadPriceBoundJan02 (price : ActualOriginalPathPriceJan02 A)
    (hp : ∀i j p,‖A.coef i j p‖≤price i j p)
    (q : ActualOldSameBareQuadPath432 A) :
    ‖actualOldSameBareQuadCoeff432 J q‖≤actualBareQuadPriceJan02 A J price q := by
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hp q.term.2.1 q.mid q.path)
      (norm_nonneg ((Real.pi:ℂ)/4))) (norm_nonneg (J q.mid q.term.2.2))
  unfold actualOldSameBareQuadCoeff432 actualBareQuadPriceJan02
  split <;> simpa only [norm_neg,norm_star,norm_mul,mul_assoc] using h

theorem actualNumberQuadPriceBoundJan02 (price : ActualOriginalPathPriceJan02 A)
    (hp : ∀i j p,‖A.coef i j p‖≤price i j p)
    (q : ActualOldNumberQuadPath432 A) :
    ‖actualOldNumberQuadCoeff432 q‖≤actualNumberQuadPriceJan02 A price q :=
  hp q.create q.remove q.path

/-- One original ad branch has modulus at most one. The original
k! remains here once, independent of time simplex. -/
def actualBareAdPriceJan02 (price : ActualOriginalPathPriceJan02 A)
    (p : ActualOldSameBareAdExpPath432 A) : ℝ :=
  (∏i:Fin p.degree,actualBareQuadPriceJan02 A J price (p.steps i).quad) /
    (p.degree.factorial:ℝ)

def actualNumberAdPriceJan02 (price : ActualOriginalPathPriceJan02 A)
    (p : ActualOldNumberAdExpPath432 A) : ℝ :=
  (∏i:Fin p.degree,actualNumberQuadPriceJan02 A price (p.steps i).quad) /
    (p.degree.factorial:ℝ)

variable (A0 : PathMatrix F F)
variable (shape : ∀i j,A.Path i j≃A0.Path i j)
variable (p1 : ActualOriginalPathPriceJan02 A)
variable (p0 : ActualOriginalPathPriceJan02 A0)

def actualBareDeltaPriceJan02 (q : ActualOldSameBareQuadPath432 A) : ℝ :=
  actualBareQuadPriceJan02 A J p1 q+
    actualBareQuadPriceJan02 A0 J p0 (actualOldSameBareQuadRelabel432 A A0 shape q)

def actualNumberDeltaPriceJan02 (q : ActualOldNumberQuadPath432 A) : ℝ :=
  actualNumberQuadPriceJan02 A p1 q+
    actualNumberQuadPriceJan02 A0 p0 (actualOldNumberQuadPull432 shape q)

theorem actualBareDeltaPriceBoundJan02
    (h1 : ∀i j p,‖A.coef i j p‖≤p1 i j p)
    (h0 : ∀i j p,‖A0.coef i j p‖≤p0 i j p)
    (q : ActualOldSameBareQuadPath432 A) :
    ‖actualOldSameBareQuadDelta432 A A0 shape J q‖≤
      actualBareDeltaPriceJan02 A J A0 shape p1 p0 q := by
  exact (norm_sub_le _ _).trans
    (add_le_add (actualBareQuadPriceBoundJan02 A J p1 h1 q)
      (actualBareQuadPriceBoundJan02 A0 J p0 h0 _))

theorem actualNumberDeltaPriceBoundJan02
    (h1 : ∀i j p,‖A.coef i j p‖≤p1 i j p)
    (h0 : ∀i j p,‖A0.coef i j p‖≤p0 i j p)
    (q : ActualOldNumberQuadPath432 A) :
    ‖actualOldNumberQuadCoeff432 q-
      actualOldNumberQuadCoeff432 (actualOldNumberQuadPull432 shape q)‖≤
      actualNumberDeltaPriceJan02 A A0 shape p1 p0 q := by
  exact (norm_sub_le _ _).trans
    (add_le_add (actualNumberQuadPriceBoundJan02 A p1 h1 q)
      (actualNumberQuadPriceBoundJan02 A0 p0 h0 _))

def actualBareDuhamelPriceJan02 (p : ActualOldSameBareDuhamelPath432 A) : ℝ :=
  actualBareDeltaPriceJan02 A J A0 shape p1 p0 p.delta*
    actualBareAdPriceJan02 A J p1 p.adL*
    actualBareAdPriceJan02 A J p1 p.adR

def actualNumberDuhamelPriceJan02 (p : ActualOldNumberDuhamelPath432 A) : ℝ :=
  actualNumberDeltaPriceJan02 A A0 shape p1 p0 p.delta*
    actualNumberAdPriceJan02 A p1 p.adL*
    actualNumberAdPriceJan02 A p1 p.adR

def actualBareWordPriceJan02 (p : List (ActualOldSameBareDuhamelPath432 A)) : ℝ :=
  (p.map (actualBareDuhamelPriceJan02 A J A0 shape p1 p0)).prod /
    (actualOldDuhamelDegreeDenominator432 (p.map (actualBareDuhamelDegreeJan02 A)):ℝ)

def actualNumberWordPriceJan02 (p : List (ActualOldNumberDuhamelPath432 A)) : ℝ :=
  (p.map (actualNumberDuhamelPriceJan02 A A0 shape p1 p0)).prod /
    (actualOldDuhamelDegreeDenominator432 (p.map (actualNumberDuhamelDegreeJan02 A)):ℝ)

variable (R : ActualOldSelectedDuhamelRegion432 F Read)
variable (s1 : ActualOriginalPathPriceJan02 R.newest)
variable (s0 : ActualOriginalPathPriceJan02 R.older)

/-- Actual direct regionPrice at the original numbered master
choice. Left projected rotation, all its number ad routes at
time1, right original number tail. SL regional scalar is NOT
included here. -/
def actualDressedRegionWordPriceJan02
    (p : ActualOldDressedRegionChoice432 R J A) : ℝ :=
  actualBareWordPriceJan02 R.newest J R.older R.samePath s1 s0
    (R.terms.get p.rotationIndex) *
  (∏i,actualNumberAdPriceJan02 A p1 (p.conjugation i).2) *
  actualNumberWordPriceJan02 A A0 shape p1 p0 p.numberTail

end Price
end Step17Source.Occupied.Marked
