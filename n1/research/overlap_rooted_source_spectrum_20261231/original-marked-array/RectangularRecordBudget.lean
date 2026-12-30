import LiteralRecordBudget
import Paper.Target

/-! Actual finite original three-list Rectangular (7) continued matrices
and literal resolved open-slot coefficients. The contraction rows below
are the existing exact numerical matrix rows, not the full path-weighted
rows needed by the connected support argument. All inputs are evaluated
at the SAME held assignment. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped BigOperators Matrix
open Matrix
open XuGap.ActualWickOrderedRecords851 XuGap.ActualWickRecordCoverage851
open OriginalOffcapInheritedThreeListPair948 OriginalActualRectangularThreeListContraction948
namespace Step17Prep.OriginalMarked
variable {S Q : Type*} [Fintype Q]

/-- Resolve every open output into its actual coarse slot. The contracted
coefficient and exact Wick sign remain, and each occurrence has its own
position index. -/
def resolvedCoefficient (c : S→S→ℂ) (O : Matrix Q S ℂ) (r : WickRecord S)
    (z : Fin r.opens.length→Q) : ℂ :=
  r.sign*pairProduct c r.pairs*∏ j,O (z j) (r.opens.get j)

def resolvedBudget (c : S→S→ℂ) (O : Matrix Q S ℂ) (h : ℝ) (w : List S) : ℝ :=
  ((actualWickRecords w).map (fun r=>∑ z : Fin r.opens.length→Q,
    ‖resolvedCoefficient c O r z‖*h^r.opens.length)).sum

theorem pairProduct_norm (c : S→S→ℂ) (ps : List (S×S)) :
    ‖pairProduct c ps‖=pairBudget (fun i j=>‖c i j‖) ps := by
  induction ps with
  | nil=>simp [pairProduct,pairBudget]
  | cons p ps ih=>
    simp only [pairProduct,pairBudget,List.map_cons,List.prod_cons] at ih ⊢
    rw [norm_mul,ih]

/-- Exact finite distributivity across ALL independently chosen open
slots, no same-output or common-site restriction. -/
theorem resolvedOpen_sum (O : Matrix Q S ℂ) (h : ℝ) (w : List S) :
    (∑ z : Fin w.length→Q,∏ j,h*‖O (z j) (w.get j)‖)=
      (w.map (fun i=>h*(∑ z,‖O z i‖))).prod := by
  classical
  rw [← Fintype.prod_sum (fun (j : Fin w.length) (z : Q)=>h*‖O z (w.get j)‖)]
  let g : S→ℝ := fun i=>h*(∑ z,‖O z i‖)
  have hm : w.map g=List.ofFn (g ∘ w.get) := by
    rw [←List.map_ofFn,List.ofFn_get]
  have hp : (w.map (fun i=>h*(∑ z,‖O z i‖))).prod =
      ∏ j : Fin w.length,h*(∑ z,‖O z (w.get j)‖) := by
    change (w.map g).prod=∏ j : Fin w.length,g (w.get j)
    rw [hm,List.prod_ofFn]
    rfl
  rw [hp]
  simp_rw [Finset.mul_sum]

/-- The scalar absolute-record sum really equals the earlier positive
record budget on the actual numerical contraction and open-coordinate
maps. This is coefficient-wise BEFORE interference between distinct
records, not an estimate by a count of matchings. -/
theorem resolvedBudget_eq (c : S→S→ℂ) (O : Matrix Q S ℂ) (h : ℝ) (w : List S) :
    resolvedBudget c O h w =
      wordBudget (fun i j=>‖c i j‖) (fun i=>h*(∑ z,‖O z i‖)) w := by
  classical
  unfold resolvedBudget wordBudget
  congr 1
  apply List.map_congr_left
  intro r hr
  have hsign := actualWickSign w r hr
  calc
    _ = ∑ z : Fin r.opens.length→Q,(pairBudget (fun i j=>‖c i j‖) r.pairs)*
      (∏ j,h*‖O (z j) (r.opens.get j)‖) := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [resolvedCoefficient,norm_mul,norm_mul,hsign,one_mul,pairProduct_norm,norm_prod]
      simp [Finset.prod_mul_distrib]
      ring
    _ = pairBudget (fun i j=>‖c i j‖) r.pairs*
          (∑ z : Fin r.opens.length→Q,∏ j,h*‖O (z j) (r.opens.get j)‖) := by
      rw [Finset.mul_sum]
    _ = _ := by rw [resolvedOpen_sum]; simp [recordBudget,mul_comm]

/-- One genuine complete numerical signed occurrence type: raw, inherited
and comparison list tag, creation/removal sign, native four-dimensional
site, spin and color. Distinct retained keys are the source's assumption;
no injectivity of site alone is used. -/
abbrev NativeOccurrence (N : ℕ+) := Fin 3 × Bool × Paper.Component N

def nativeList {N : ℕ+} (i : NativeOccurrence N) : ActualList :=
  if i.1.val=0 then .raw else if i.1.val=1 then .inherited else .comparison

def nativeRoot {N : ℕ+} (i : NativeOccurrence N) : Paper.Lattice N := i.2.2.1

/-- Literal continued pair matrix from Rectangular (7): the raw and
continued inherited/comparison arguments X,Y, the SAME oblique
transfer M, and the exact ordered mixed versus antisymmetrized internal
pair rule. -/
def actualContinuedContract {F : Type*} [Fintype F] [DecidableEq F]
    {N : ℕ+} (M : Matrix F F ℂ) (X : Matrix F (NativeOccurrence N) ℂ)
    (Y : Matrix (NativeOccurrence N) F ℂ) : NativeOccurrence N→NativeOccurrence N→ℂ :=
  continuedPair nativeList (orderedContract M X Y)

def continuedBound (b x y : ℝ) : ℝ := max 1 (2*(2*(y*b*x)))

/-- Exact numerical matrix sender bound on all literal signed keys,
including both complete original matrix row and column costs. -/
theorem actualContinuedContract_row {F : Type*} [Fintype F] [DecidableEq F]
    {N : ℕ+} (M : Matrix F F ℂ) (X : Matrix F (NativeOccurrence N) ℂ)
    (Y : Matrix (NativeOccurrence N) F ℂ) (b x y : ℝ)
    (hb : 0≤b) (hx : 0≤x) (hy : 0≤y)
    (hM : BothBound M b) (hMc : BothBound (1-M) b)
    (hX : BothBound X x) (hY : BothBound Y y) (i : NativeOccurrence N) :
    ∑ j,‖actualContinuedContract M X Y i j‖≤continuedBound b x y := by
  have hC := rectangular_contract_bound M X Y b x y hb hx hy hM hMc hX hY
  exact (continuedPair_row_le (nativeList (N:=N)) (orderedContract M X Y) (2*(y*b*x))
    hC.1 hC.2 i).trans (le_max_right _ _)

/-- Actual finite numerical three-list coefficient budget, with the
genuine coarse open row price explicit. The same X,Y,M, open matrix O
and ordered word are used for EVERY record. Open charge h is on each
actual surviving coarse letter; inflating B to >=1 follows Regions §2.
The source's decorated path-row producer and conditional integration
are separate analytic requirements. -/
theorem actual_rectangular_marked_budget {F : Type*} [Fintype F] [DecidableEq F]
    {N : ℕ+} (M : Matrix F F ℂ) (X : Matrix F (NativeOccurrence N) ℂ)
    (Y : Matrix (NativeOccurrence N) F ℂ) (O : Matrix Q (NativeOccurrence N) ℂ)
    (b x y s h : ℝ) (hb : 0≤b) (hx : 0≤x) (hy : 0≤y) (hs : 0≤s) (hh : 0≤h)
    (hM : BothBound M b) (hMc : BothBound (1-M) b)
    (hX : BothBound X x) (hY : BothBound Y y)
    (hO : ∀i,∑ z,‖O z i‖≤s) (w : List (NativeOccurrence N)) (hw : w.Nodup) :
    resolvedBudget (actualContinuedContract M X Y) O h w≤
      (h*s+2*Real.sqrt (continuedBound b x y))^w.length := by
  rw [resolvedBudget_eq]
  exact literalWickBudget_le (fun i j=>‖actualContinuedContract M X Y i j‖)
    (fun _ _=>norm_nonneg _) (fun i=>h*(∑ z,‖O z i‖)) (h*s) (continuedBound b x y)
    (fun _=>mul_nonneg hh (Finset.sum_nonneg fun _ _=>norm_nonneg _)) (mul_nonneg hh hs)
    (fun i=>mul_le_mul_of_nonneg_left (hO i) hh)
    (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
    (actualContinuedContract_row M X Y b x y hb hx hy hM hMc hX hY) w hw

/-- Method-level nonimplication: a numerical matrix entry with zero net
coefficient need not bound the absolute sum of two distinct retained
path-support contributions. Distinct paths here are bookkeeping tags;
this does not assert such an arbitrarily large family is physically
realized. The true grouped path coefficient estimate is indispensable. -/
theorem netEntry_no_absolute_bound (B : ℝ) :
    ∃ a b : ℂ,a+b=0 ∧ B<‖a‖+‖b‖ := by
  let a : ℂ := ((|B|+1:ℝ):ℂ)
  refine ⟨a,-a,add_neg_cancel _,?_⟩
  rw [norm_neg]
  change B<‖((|B|+1:ℝ):ℂ)‖+‖((|B|+1:ℝ):ℂ)‖
  rw [Complex.norm_real,Real.norm_of_nonneg (by positivity : 0≤|B|+1)]
  linarith [le_abs_self B,abs_nonneg B]

end Step17Prep.OriginalMarked
