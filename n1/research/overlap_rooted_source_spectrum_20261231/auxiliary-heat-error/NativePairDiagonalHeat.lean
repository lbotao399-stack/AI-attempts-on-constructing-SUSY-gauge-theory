import NativeCAR432
import PairedHeatKetError
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.List.Nodup

/-! Literal native CAR bit matrices in the selected paired eigenframe.
The diagonal exponential acts on the whole ordered pair ket. No
independent Gibbs density or expectation normalization. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
noncomputable section
namespace Step18Aux.Heat
open TwistedVacuum Matrix NormedSpace
open scoped BigOperators Matrix.Norms.L2Operator
variable {J : Type} [Fintype J] [DecidableEq J]
abbrev PairBit (J : Type) := J×Fin 2
abbrev PairState (J : Type) := TwistedVacuum.State (PairBit J)

def pairState (o : Pattern J) : PairState J := fun i=>o i.1
theorem pairState_injective : Function.Injective (pairState (J:=J)) := by
  intro o p h
  funext j
  exact congrFun h (j,0)

def stateEnergy (lam : J→ℝ) (s : PairState J) : ℂ :=
  ∑ i : PairBit J, if s i then (lam i.1:ℂ) else 0

theorem actual_number_diagonal {Q : Type} [Fintype Q] [DecidableEq Q] (i : Q) :
    act true i * act false i = diagonal (fun r : State Q=>if r i then (1:ℂ) else 0) := by
  ext r s
  rw [act_mul]
  by_cases h:r i=true
  · have ht : toggle i r i=false := by simp [toggle_same,h]
    simp [act,h,ht,toggle_twice,no_change,diagonal_apply,mul_ite,string_unit]
    by_cases hrs:r=s
    · subst s; simp
    · simp [hrs,Ne.symm hrs]
  · simp [h,diagonal_apply]

theorem native_pair_quantize_diagonal (lam : J→ℝ) :
    many (diagonal (fun i : PairBit J=>(lam i.1:ℂ))) = diagonal (stateEnergy lam) := by
  unfold many stateEnergy
  simp_rw [diagonal_apply]
  -- only equal one-particle slots survive.
  have he : ∀ i : PairBit J,
      (∑ j : PairBit J, (if i=j then (lam i.1:ℂ) else 0) • (act true i*act false j)) =
        (lam i.1:ℂ) • (act true i*act false i) := by
    intro i
    simp only [ite_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  simp_rw [he,actual_number_diagonal]
  ext r s
  rw [Matrix.sum_apply]
  by_cases hrs:r=s
  · subst s
    simp only [Matrix.smul_apply,diagonal_apply_eq,smul_eq_mul,mul_ite,mul_one,mul_zero]
  · simp [Matrix.smul_apply,hrs]

theorem stateEnergy_pair (lam : J→ℝ) (o : Pattern J) :
    stateEnergy lam (pairState o)=(ActualHeatPairCoefficient432.energy lam o:ℂ) := by
  unfold stateEnergy ActualHeatPairCoefficient432.energy pairState
  rw [Fintype.sum_prod_type]
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  rw [Fin.sum_univ_two]
  by_cases h:o j=true
  · simp [h]; ring
  · simp [h]

/-- Scalar exponential of the literal native number operator, with every
paired occupation deriving its coefficient from the actual matrix exp. -/
theorem native_pair_exp_diagonal (lam : J→ℝ) (u : ℝ) :
    exp ((u:ℂ) • many (diagonal (fun i : PairBit J=>(lam i.1:ℂ)))) =
      diagonal (fun s=>exp ((u:ℂ)*stateEnergy lam s)) := by
  rw [native_pair_quantize_diagonal,←Matrix.diagonal_smul,Matrix.exp_diagonal,Pi.exp_def]
  rfl

def emptyState {Q : Type} : State Q := fun _=>false

def occupiedOf {Q : Type} [DecidableEq Q] (l : List Q) : State Q :=
  fun i=>decide (i∈l)

def phaseOf {Q : Type} [Fintype Q] [DecidableEq Q] : List Q→ℂ
  | [] => 1
  | i::l => stringSign i (toggle i (occupiedOf l))*phaseOf l

def createWord {Q : Type} [Fintype Q] [DecidableEq Q] (l : List Q) : Mat (State Q) :=
  (l.map (act true)).prod

theorem no_duplicate_toggle {Q : Type} [DecidableEq Q] (i : Q) (l : List Q)
    (hi : i∉l) : toggle i (occupiedOf l)=occupiedOf (i::l) := by
  funext j
  by_cases hj:j=i
  · subst j
    simp [toggle_same,occupiedOf,hi]
  · rw [toggle_other hj,occupiedOf,occupiedOf]
    simp [hj]

theorem act_column {Q : Type} [Fintype Q] [DecidableEq Q] (i : Q) (r : State Q)
    (hi:r i=false) :
    act true i *ᵥ Pi.single r (1:ℂ) =
      stringSign i (toggle i r) • Pi.single (toggle i r) 1 := by
  rw [Matrix.mulVec_single_one]
  funext s
  have he : r=toggle i s ↔ s=toggle i r := by
    constructor <;> intro h <;> rw [h,toggle_twice]
  by_cases h:s=toggle i r
  · subst s
    simp [Matrix.col,act,toggle_same,toggle_twice,hi]
  · simp [Matrix.col,act,he,h]

theorem stringSign_norm {Q : Type} [Fintype Q] [DecidableEq Q] (i : Q) (r : State Q) :
    ‖stringSign i r‖=1 := by
  have he := congrArg norm (string_unit i r)
  rw [norm_mul,norm_one] at he
  nlinarith [norm_nonneg (stringSign i r)]

theorem phase_norm {Q : Type} [Fintype Q] [DecidableEq Q] (l : List Q) :
    ‖phaseOf l‖=1 := by
  induction l with
  | nil => simp [phaseOf]
  | cons i l ih => simp [phaseOf,stringSign_norm,ih]

/-- Actual product of native creation matrices, each occupied slot once.
The orientation sign comes from the literal string CAR, not an arbitrary
phase assumption. -/
theorem createWord_column {Q : Type} [Fintype Q] [DecidableEq Q]
    (l : List Q) (h : l.Nodup) :
    createWord l *ᵥ Pi.single (emptyState : State Q) (1:ℂ) =
      phaseOf l • Pi.single (occupiedOf l) 1 := by
  induction l with
  | nil =>
    have he : (occupiedOf ([]:List Q))=emptyState := by funext i; simp [occupiedOf,emptyState]
    simp [createWord,phaseOf,he]
    funext t
    simp [Matrix.col,Matrix.one_apply,Pi.single_apply]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp h
    unfold createWord
    simp only [List.map_cons,List.prod_cons]
    rw [←Matrix.mulVec_mulVec]
    change act true i *ᵥ (createWord l *ᵥ Pi.single emptyState 1)=_
    rw [ih hl,Matrix.mulVec_smul,act_column _ _ (by simp [occupiedOf,hi]),no_duplicate_toggle i l hi]
    rw [phaseOf,smul_smul,mul_comm]
    rw [no_duplicate_toggle i l hi]

/-- Keep each pair in the order (0,1) and the complete actual finite pair
label roster once. Repeated occupancy patterns excluded by construction. -/
def pairedSlots (o : Pattern J) : List (PairBit J) :=
  ((Finset.univ.filter fun j=>o j).toList).flatMap (fun j=>[(j,0),(j,1)])

theorem pairedSlots_nodup (o : Pattern J) : (pairedSlots o).Nodup := by
  unfold pairedSlots
  rw [List.nodup_flatMap]
  constructor
  · intro j _
    simp
  · apply (Finset.nodup_toList _).imp
    intro i j hij
    change List.Disjoint [(i,0),(i,1)] [(j,0),(j,1)]
    rw [List.disjoint_iff_ne]
    intro a ha b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> intro h <;> exact hij (congrArg Prod.fst h)

theorem pairedSlots_state (o : Pattern J) : occupiedOf (pairedSlots o)=pairState o := by
  funext i
  rcases i with ⟨j,k⟩
  have he : (j,k)∈pairedSlots o ↔ o j=true := by
    unfold pairedSlots
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨v,hv,hm⟩
      have ho := (Finset.mem_filter.mp (Finset.mem_toList.mp hv)).2
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with hm|hm
      · have hh:j=v:=congrArg Prod.fst hm
        rwa [hh]
      · have hh:j=v:=congrArg Prod.fst hm
        rwa [hh]
    · intro ho
      refine ⟨j,Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ho⟩),?_⟩
      fin_cases k <;> simp
  by_cases ho:o j=true
  · have hm:=he.mpr ho
    simp [occupiedOf,pairState,hm,ho]
  · have hm: (j,k)∉pairedSlots o := fun h=>ho (he.mp h)
    simp [occupiedOf,pairState,hm,ho]

def nativePairColumn (o : Pattern J) : PairState J→ℂ :=
  createWord (pairedSlots o) *ᵥ Pi.single emptyState 1

theorem nativePairColumn_exact (o : Pattern J) :
    nativePairColumn o=phaseOf (pairedSlots o)•Pi.single (pairState o) 1 := by
  unfold nativePairColumn
  rw [createWord_column _ (pairedSlots_nodup o),pairedSlots_state]

theorem nativePairColumn_exp (lam : J→ℝ) (u : ℝ) (o : Pattern J) :
    exp ((u:ℂ)•many (diagonal (fun i : PairBit J=>(lam i.1:ℂ)))) *ᵥ nativePairColumn o =
      (Real.exp (u*ActualHeatPairCoefficient432.energy lam o):ℂ)•nativePairColumn o := by
  rw [native_pair_exp_diagonal,nativePairColumn_exact,Matrix.mulVec_smul,
    Matrix.diagonal_mulVec_single,mul_one,stateEnergy_pair,←Complex.ofReal_mul]
  have he : exp ((u*ActualHeatPairCoefficient432.energy lam o:ℝ):ℂ)=
      (Real.exp (u*ActualHeatPairCoefficient432.energy lam o):ℂ) := by
    rw [←Complex.exp_eq_exp_ℂ,←Complex.ofReal_exp]
  rw [he]
  funext s
  by_cases hs:s=pairState o <;> simp [hs,mul_comm]

/-- The sum of all actual pair-created columns is the all-paired input
ket, in this oriented frame. Native matrix heat acts on every component
with its actual coefficient, with the same phase on both sides. -/
def nativeInitialPairKet : PairState J→ℂ := ∑ o : Pattern J,nativePairColumn o

theorem native_heat_pairs_all (lam : J→ℝ) (u : ℝ) :
    exp ((u:ℂ)•many (diagonal (fun i : PairBit J=>(lam i.1:ℂ)))) *ᵥ nativeInitialPairKet =
      ∑ o : Pattern J,
        (Real.exp (u*ActualHeatPairCoefficient432.plusEnergy lam):ℂ) •
          ((Real.exp (-u*ActualHeatPairCoefficient432.mismatch lam o):ℂ)•nativePairColumn o) := by
  unfold nativeInitialPairKet
  rw [Matrix.mulVec_sum]
  apply Finset.sum_congr rfl
  intro o _
  rw [nativePairColumn_exp,ActualHeatPairCoefficient432.heatCoefficient,Complex.ofReal_mul,smul_smul]

#print axioms actual_number_diagonal
#print axioms native_pair_quantize_diagonal
#print axioms native_pair_exp_diagonal
#print axioms createWord_column
#print axioms phase_norm
#print axioms pairedSlots_state
#print axioms nativePairColumn_exact
#print axioms nativePairColumn_exp
#print axioms native_heat_pairs_all
end Step18Aux.Heat
