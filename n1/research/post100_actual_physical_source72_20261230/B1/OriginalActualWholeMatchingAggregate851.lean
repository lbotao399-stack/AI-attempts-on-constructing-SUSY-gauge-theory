import XuGap.OriginalMarkedJoinedMatchingPrice944
import OriginalActualThreeListArgumentMatrices948
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

noncomputable section
open scoped BigOperators Matrix
open Finset
namespace XuGap.MagneticGrid

/-- Every actual signed slot has one finite decoration. The full
target key is retained, even if absent from the actual chosen roster. -/
abbrev ActualChoice851 (K : Type) := Sum Unit (Sum K Unit)

def actualChoiceDecoration851 {K : Type} : ActualChoice851 K → OriginalJoinedDecoration944 K
  | .inl _ => .openSlot
  | .inr (.inl k) => .send k
  | .inr (.inr _) => .accept

def actualChoiceBare851 {K : Type} (opn : ℝ) (pair : K → ℝ)
    (h : ℝ) : ActualChoice851 K → ℝ
  | .inl _ => opn
  | .inr (.inl k) => pair k / h^2
  | .inr (.inr _) => 1

def actualChoicePrice851 {K : Type} (opn : ℝ) (pair : K → ℝ)
    (h u : ℝ) : ActualChoice851 K → ℝ
  | .inl _ => opn
  | .inr (.inl k) => pair k / (u*h^2)
  | .inr (.inr _) => u

/-- The actual artificial sender/acceptor price is attached to the
same literal valid decoration whose full target was registered. -/
theorem actualWholeValidMatchingCancel851 {S K : Type}
    [Fintype S] [LT K] (key : S ↪ K)
    (D : S → ActualChoice851 K) (opn : S → ℝ) (pair : S → K → ℝ)
    (h u : ℝ) (hu : u ≠ 0)
    (hv : originalJoinedDecorationValid944 key (fun s => actualChoiceDecoration851 (D s))) :
    (∏ s, actualChoicePrice851 (opn s) (pair s) h u (D s)) =
      ∏ s, actualChoiceBare851 (opn s) (pair s) h (D s) := by
  classical
  let E : S → OriginalJoinedDecoration944 K := fun s => actualChoiceDecoration851 (D s)
  letI : Fintype (originalJoinedAcceptor944 E) := by
    unfold originalJoinedAcceptor944
    infer_instance
  letI : Fintype (originalJoinedSender944 E) := by
    unfold originalJoinedSender944
    infer_instance
  let pa : S → Prop := fun s => E s = .accept
  let ps : S → Prop := fun s => ∃ k, E s = .send k
  have heach (s : S) :
      actualChoicePrice851 (opn s) (pair s) h u (D s) =
        actualChoiceBare851 (opn s) (pair s) h (D s) *
          ((if pa s then u else 1)/(if ps s then u else 1)) := by
    unfold pa ps E
    cases hD : D s with
    | inl z => simp [hD, actualChoicePrice851, actualChoiceBare851,
        actualChoiceDecoration851]
    | inr z =>
        cases z with
        | inl k =>
          simp [hD, actualChoicePrice851, actualChoiceBare851,
            actualChoiceDecoration851]
          rw [← one_div u, div_mul_div_comm]
          simp [mul_comm u (h^2)]
        | inr z => simp [hD, actualChoicePrice851, actualChoiceBare851,
            actualChoiceDecoration851]
  rw [show (∏ s, actualChoicePrice851 (opn s) (pair s) h u (D s)) =
      ∏ s, actualChoiceBare851 (opn s) (pair s) h (D s) *
        ((if pa s then u else 1)/(if ps s then u else 1)) by
      exact Finset.prod_congr rfl (fun s _ => heach s)]
  rw [Finset.prod_mul_distrib, Finset.prod_div_distrib]
  have ha : (∏ s : S, if pa s then u else 1) =
      u^(Fintype.card (originalJoinedAcceptor944 E)) := by
    rw [Finset.prod_ite]
    simp only [Finset.prod_const, one_pow, mul_one]
    have hc := (Fintype.card_subtype pa).symm
    rw [hc]
    rfl
  have hs : (∏ s : S, if ps s then u else 1) =
      u^(Fintype.card (originalJoinedSender944 E)) := by
    rw [Finset.prod_ite]
    simp only [Finset.prod_const, one_pow, mul_one]
    have hc := (Fintype.card_subtype ps).symm
    rw [hc]
    rfl
  rw [ha,hs,originalJoinedMatchingPriceCancel944 key E hv u hu,mul_one]

noncomputable def actualValidBareWeight851 {S K : Type} [Fintype S] [LT K]
    (key : S ↪ K) (D : S → ActualChoice851 K) (opn : S → ℝ)
    (pair : S → K → ℝ) (h : ℝ) : ℝ := by
  classical
  exact if originalJoinedDecorationValid944 key (fun s => actualChoiceDecoration851 (D s))
    then ∏ s, actualChoiceBare851 (opn s) (pair s) h (D s) else 0

/-- Sum every literal valid choice, then drop only the matching predicate
in the positive priced majorant. This is an aggregate over the actual
finite slot key list, not an independently evaluated product of words. -/
theorem actualWholeValidMatchingAggregate851 {S K : Type}
    [Fintype S] [DecidableEq S] [Fintype K] [LT K] (key : S ↪ K)
    (opn : S → ℝ) (pair : S → K → ℝ)
    (h u r : ℝ) (hu : 0 < u)
    (hop : ∀ s, 0 ≤ opn s) (hp : ∀ s k, 0 ≤ pair s k)
    (hcost : ∀ s, opn s + (∑ k, pair s k)/(u*h^2) + u ≤ r) :
    (∑ D : S → ActualChoice851 K, actualValidBareWeight851 key D opn pair h)
      ≤ r^(Fintype.card S) := by
  classical
  have hn (s : S) (d : ActualChoice851 K) :
      0 ≤ actualChoicePrice851 (opn s) (pair s) h u d := by
    cases d with
    | inl z => exact hop s
    | inr z =>
      cases z with
      | inl k => exact div_nonneg (hp s k) (mul_nonneg hu.le (sq_nonneg h))
      | inr z => exact hu.le
  have hrow (s : S) : (∑ d : ActualChoice851 K,
      actualChoicePrice851 (opn s) (pair s) h u d) ≤ r := by
    have he : (∑ d : ActualChoice851 K,
        actualChoicePrice851 (opn s) (pair s) h u d) =
        opn s + (∑ k, pair s k)/(u*h^2) + u := by
      simp [ActualChoice851, Fintype.sum_sum_type, actualChoicePrice851,
        Finset.sum_div, add_assoc]
    rw [he]
    exact hcost s
  calc
    _ ≤ ∑ D : S → ActualChoice851 K,
        ∏ s, actualChoicePrice851 (opn s) (pair s) h u (D s) := by
      apply Finset.sum_le_sum
      intro D _
      unfold actualValidBareWeight851
      by_cases hv : originalJoinedDecorationValid944 key
          (fun s => actualChoiceDecoration851 (D s))
      · rw [if_pos hv, actualWholeValidMatchingCancel851 key D opn pair h u hu.ne' hv]
      · rw [if_neg hv]
        exact Finset.prod_nonneg (fun i _ => hn i (D i))
    _ = ∏ s, ∑ d : ActualChoice851 K,
        actualChoicePrice851 (opn s) (pair s) h u d := by rw [Fintype.prod_sum]
    _ ≤ ∏ _s : S, r := Finset.prod_le_prod (fun s _ => Finset.sum_nonneg (fun d _ => hn s d))
      (fun s _ => hrow s)
    _ = _ := by rw [Finset.prod_const, Fintype.card]


open OriginalActualThreeListArgumentMatrices948
open OriginalActualRectangularThreeListContraction948

/-- Full finite actual rectangular three-list valid matching aggregate,
with original literal coordinate embedding and per-slot physical open
majorant. Matrix numerical row/col bounds are actual primitive inputs;
the finite aggregate itself is not supplied as an extra cap. -/
theorem actualFullThreeListAggregate851 {f S : Type}
    [Fintype f] [DecidableEq f] [Fintype S] [DecidableEq S]
    [LT (ActualSlots f)] (key : S ↪ ActualSlots f)
    (Pplus Pminus J P M : Matrix f f ℂ) (opn : S → ℝ)
    (rp rm sj p b h a : ℝ)
    (hrp : 0 ≤ rp) (hrm : 0 ≤ rm) (hsj : 0 ≤ sj) (hp : 0 ≤ p)
    (hb : 0 < b) (hh : 0 < h)
    (hPplus : BothBound Pplus rp) (hPminus : BothBound Pminus rm)
    (hJ : BothBound J sj) (hP : BothBound P p) (hPc : BothBound (1-P) p)
    (hM : BothBound M b) (hMc : BothBound (1-M) b)
    (hopn : ∀ s, 0 ≤ opn s) (hopen : ∀ s, opn s ≤ a) :
    let x := rp*sj+(p+1)
    let y := rm+(p+1)
    let u := Real.sqrt (2*(2*(y*b*x)))/h
    let pair := fun s k => ‖OriginalOffcapInheritedThreeListPair948.continuedPair actualSide
          (orderedContract M (actualCreation Pplus J P) (actualRemoval Pminus P)) (key s) k‖
    (∑ D : S → ActualChoice851 (ActualSlots f),
        actualValidBareWeight851 key D opn pair h) ≤ (a+2*u)^(Fintype.card S) := by
  classical
  intro x y u pair
  have hx : 0 < x := by dsimp [x]; nlinarith [mul_nonneg hrp hsj]
  have hy : 0 < y := by dsimp [y]; linarith
  have hu : 0 < u := by
    dsimp [u]
    exact div_pos (Real.sqrt_pos.2 (mul_pos (by norm_num)
      (mul_pos (by norm_num) (mul_pos (mul_pos hy hb) hx)))) hh
  apply actualWholeValidMatchingAggregate851 key opn pair h u (a+2*u)
    hu hopn (fun _ _ => norm_nonneg _)
  intro s
  have hslot := actual_full_three_list_price Pplus Pminus J P M rp rm sj p b h a
    hrp hrm hsj hp hb hh hPplus hPminus hJ hP hPc hM hMc (key s)
  change a+(∑ k, pair s k)/(u*h^2)+u ≤ a+2*u at hslot
  linarith [hopen s]


/-- A local decoration can now retain its literal path/target occurrence.
The signed key controls matching; different full path labels mapping to
one key remain DIFFERENT elements of the supplied finite roster. -/
noncomputable def actualPathAux851 {K : Type} (u : ℝ) (d : ActualChoice851 K) : ℝ :=
  match d with
  | .inl _ => 1
  | .inr (.inl _) => 1/u
  | .inr (.inr _) => u

theorem actualMatchingAuxOnly851 {S K : Type} [Fintype S] [LT K]
    (key : S ↪ K) (D : S → ActualChoice851 K) (u : ℝ) (hu : u ≠ 0)
    (hv : originalJoinedDecorationValid944 key (fun s => actualChoiceDecoration851 (D s))) :
    (∏ s, actualPathAux851 u (D s)) = 1 := by
  classical
  let E : S → OriginalJoinedDecoration944 K := fun s => actualChoiceDecoration851 (D s)
  letI : Fintype (originalJoinedAcceptor944 E) := by
    unfold originalJoinedAcceptor944
    infer_instance
  letI : Fintype (originalJoinedSender944 E) := by
    unfold originalJoinedSender944
    infer_instance
  let pa : S → Prop := fun s => E s = .accept
  let ps : S → Prop := fun s => ∃ k, E s = .send k
  have hpoint (s : S) : actualPathAux851 u (D s) =
      (if pa s then u else 1)/(if ps s then u else 1) := by
    unfold pa ps E
    cases hD : D s with
    | inl z => simp [hD, actualPathAux851, actualChoiceDecoration851]
    | inr z => cases z <;> simp [hD, actualPathAux851, actualChoiceDecoration851]
  rw [show (∏ s, actualPathAux851 u (D s)) =
      ∏ s, (if pa s then u else 1)/(if ps s then u else 1) by
      exact Finset.prod_congr rfl (fun s _ => hpoint s),
    Finset.prod_div_distrib]
  have ha : (∏ s : S, if pa s then u else 1) =
      u^(Fintype.card (originalJoinedAcceptor944 E)) := by
    rw [Finset.prod_ite]
    simp only [Finset.prod_const, one_pow, mul_one]
    have hc := (Fintype.card_subtype pa).symm
    rw [hc]
    rfl
  have hs : (∏ s : S, if ps s then u else 1) =
      u^(Fintype.card (originalJoinedSender944 E)) := by
    rw [Finset.prod_ite]
    simp only [Finset.prod_const, one_pow, mul_one]
    have hc := (Fintype.card_subtype ps).symm
    rw [hc]
    rfl
  rw [ha,hs,originalJoinedMatchingPriceCancel944 key E hv u hu]

noncomputable def actualValidPathBareWeight851 {S K : Type} [Fintype S] [LT K]
    {T : S → Type*} (key : S ↪ K)
    (dec : ∀ s, T s → ActualChoice851 K) (w : ∀ s, T s → ℝ)
    (d : ∀ s, T s) : ℝ := by
  classical
  exact if originalJoinedDecorationValid944 key
      (fun s => actualChoiceDecoration851 (dec s (d s)))
    then ∏ s, w s (d s) else 0

/-- Full path-resolved aggregate. Every true endpoint/path variant is a
separate occurrence in T s; only its matching key is projected. Actual
value/path absolute sums at a slot, not abs of a previously signed
matrix entry, provide the priced row hypothesis. -/
theorem actualFullPathMatchingAggregate851 {S K : Type}
    [Fintype S] [DecidableEq S] [LT K] {T : S → Type*} [∀ s, Fintype (T s)]
    (key : S ↪ K) (dec : ∀ s, T s → ActualChoice851 K)
    (w : ∀ s, T s → ℝ) (u r : ℝ) (hu : 0 < u)
    (hw : ∀ s t, 0 ≤ w s t)
    (hrow : ∀ s, ∑ t, w s t * actualPathAux851 u (dec s t) ≤ r) :
    (∑ d : ∀ s, T s, actualValidPathBareWeight851 key dec w d)
      ≤ r^(Fintype.card S) := by
  classical
  have hn (s : S) (t : T s) : 0 ≤ w s t * actualPathAux851 u (dec s t) := by
    apply mul_nonneg (hw s t)
    unfold actualPathAux851
    split <;> positivity
  calc
    _ ≤ ∑ d : ∀ s, T s, ∏ s, w s (d s) * actualPathAux851 u (dec s (d s)) := by
      apply Finset.sum_le_sum
      intro d _
      unfold actualValidPathBareWeight851
      by_cases hv : originalJoinedDecorationValid944 key
          (fun s => actualChoiceDecoration851 (dec s (d s)))
      · rw [if_pos hv, Finset.prod_mul_distrib,
          actualMatchingAuxOnly851 key (fun s => dec s (d s)) u hu.ne' hv, mul_one]
      · rw [if_neg hv]
        exact Finset.prod_nonneg (fun s _ => hn s (d s))
    _ = ∏ s, ∑ t, w s t * actualPathAux851 u (dec s t) := by
      rw [Fintype.prod_sum]
    _ ≤ ∏ _s : S, r := Finset.prod_le_prod
      (fun s _ => Finset.sum_nonneg (fun t _ => hn s t)) (fun s _ => hrow s)
    _ = _ := by rw [Finset.prod_const, Fintype.card]

/-- Signed payload terms from a finite physical decoration sum have
the actual base-envelope receiver; invalid decorations exactly zero.
Literal complete physical term majorants remain explicit input. -/
theorem actualFullPathSignedPayloadBound851 {S K : Type}
    [Fintype S] [DecidableEq S] [LT K] {T : S → Type*} [∀ s, Fintype (T s)]
    (key : S ↪ K) (dec : ∀ s, T s → ActualChoice851 K)
    (w : ∀ s, T s → ℝ) (u r : ℝ) (hu : 0 < u)
    (hw : ∀ s t, 0 ≤ w s t)
    (hrow : ∀ s, ∑ t, w s t * actualPathAux851 u (dec s t) ≤ r)
    (payload : (∀ s, T s) → ℂ)
    (hterm : ∀ d, ‖payload d‖ ≤ actualValidPathBareWeight851 key dec w d) :
    ‖∑ d, payload d‖ ≤ r^(Fintype.card S) := by
  classical
  calc
    ‖∑ d, payload d‖ ≤ ∑ d, ‖payload d‖ := norm_sum_le _ _
    _ ≤ ∑ d, actualValidPathBareWeight851 key dec w d :=
      Finset.sum_le_sum (fun d _ => hterm d)
    _ ≤ _ := actualFullPathMatchingAggregate851 key dec w u r hu hw hrow

#print axioms actualMatchingAuxOnly851
#print axioms actualFullPathMatchingAggregate851
#print axioms actualFullPathSignedPayloadBound851
#print axioms actualFullThreeListAggregate851
#print axioms actualWholeValidMatchingCancel851
#print axioms actualWholeValidMatchingAggregate851
end XuGap.MagneticGrid
