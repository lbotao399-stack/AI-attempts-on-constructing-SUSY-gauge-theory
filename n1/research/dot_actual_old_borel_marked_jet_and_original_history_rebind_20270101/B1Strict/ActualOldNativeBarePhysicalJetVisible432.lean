import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Data.Complex.Basic

/-! Exact original ActualExteriorCoefficientRead851 output basis
and coordinate definitions, extracted unchanged for isolated native
replay. Do not coimport with the original defining module. -/
noncomputable section
namespace XuGap.ActualExteriorCoefficientRead851
variable {O:Type}[LinearOrder O]
local notation "V" => (O→₀ℂ)
local notation "Ext" => ExteriorAlgebra ℂ V
def actualOutputBasis : Module.Basis (Finset O) ℂ Ext :=
  (Finsupp.basisSingleOne (R:=ℂ) (ι:=O)).ExteriorAlgebra
def actualOutputCoefficient (target:Finset O):Ext→ₗ[ℂ] ℂ:=
  (actualOutputBasis (O:=O)).coord target
end XuGap.ActualExteriorCoefficientRead851

open scoped BigOperators
open XuGap.ActualExteriorCoefficientRead851
namespace ActualOldNativeBareTest432
variable {O : Type} [Fintype O] [LinearOrder O]
variable {k : ℕ}
local notation "V" => (O→₀ℂ)
local notation "W" => (Fin k→₀ℂ)
local notation "Ext" => ExteriorAlgebra ℂ V
local notation "ExtW" => ExteriorAlgebra ℂ W

def testVector (f : Fin k → O → ℂ) (o : O) : W :=
  ∑ j : Fin k, f j o • Finsupp.single j 1

def testLinear (f : Fin k → O → ℂ) : V →ₗ[ℂ] W :=
  (Finsupp.basisSingleOne (R:=ℂ) (ι:=O)).constr ℂ (testVector f)

def testExterior (f : Fin k → O → ℂ) : Ext →ₐ[ℂ] ExtW :=
  ExteriorAlgebra.map (testLinear f)

def testRead (f : Fin k → O → ℂ) : Ext →ₗ[ℂ] ℂ :=
  (actualOutputCoefficient (Finset.univ : Finset (Fin k))).comp (testExterior f).toLinearMap

theorem testLinear_basis (f : Fin k → O → ℂ) (o : O) :
    testLinear f (Finsupp.single o 1)=testVector f o := by
  unfold testLinear
  simpa only [Finsupp.coe_basisSingleOne] using
    (Module.Basis.constr_basis (Finsupp.basisSingleOne (R:=ℂ) (ι:=O)) ℂ
     (testVector f) o)

theorem testRead_expansion (f : Fin k → O → ℂ) (F : Ext) :
    testRead f F=∑ o : Finset O, testRead f (actualOutputBasis o) * actualOutputCoefficient o F := by
  classical
  conv_lhs => rw [← (actualOutputBasis (O:=O)).sum_repr F]
  simp only [map_sum,map_smul,smul_eq_mul,actualOutputCoefficient,Module.Basis.coord_apply,mul_comm]

end ActualOldNativeBareTest432

namespace Step17Source.Occupied.HardTwo
open XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators
variable {O:Type}[LinearOrder O]
local notation "V" => (O→₀ℂ)
local notation "Ext" => ExteriorAlgebra ℂ V
def actualExteriorVectorWord432 (l:List V):Ext:=(l.map (ExteriorAlgebra.ι ℂ)).prod
theorem actualSortedOutputBasisVectorWord432 (w:List O)(hw:w.Pairwise (·<·)):
    actualOutputBasis (O:=O) w.toFinset=
      actualExteriorVectorWord432 (w.map (fun i=>(Finsupp.single i 1:V))):=by
  classical
  let f : Fin w.length ↪o O:=OrderEmbedding.ofStrictMono w.get (fun _ _ h=>hw.rel_get_of_lt h)
  let s:=Set.powersetCard.ofFinEmbEquiv f
  have hs:s.val=w.toFinset:=by
    ext i
    change i∈s ↔ i∈w.toFinset
    rw [show s=Set.powersetCard.ofFinEmbEquiv f by rfl,
      Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range,List.mem_toFinset]
    change (∃j:Fin w.length,f j=i)↔i∈w
    exact List.mem_iff_get.symm
  rw [←hs]
  unfold actualOutputBasis
  rw [ExteriorAlgebra.basis_apply_powersetCard]
  change ExteriorAlgebra.ιMulti ℂ w.length
    ((Finsupp.basisSingleOne (R:=ℂ) (ι:=O)) ∘ (Set.powersetCard.ofFinEmbEquiv.symm s))=_
  rw [show Set.powersetCard.ofFinEmbEquiv.symm s=f by exact Set.powersetCard.ofFinEmbEquiv.symm_apply_apply f]
  rw [ExteriorAlgebra.ιMulti_apply]
  unfold actualExteriorVectorWord432
  rw [List.map_map]
  have hl:List.ofFn (fun i:Fin w.length=>w.get i)=w:=List.ofFn_getElem
  have hm:List.ofFn (fun i:Fin w.length=>ExteriorAlgebra.ι ℂ (Finsupp.single (w.get i) (1:ℂ)))=
      w.map (fun i=>ExteriorAlgebra.ι ℂ (Finsupp.single i (1:ℂ))):=by
    change List.ofFn ((fun i=>ExteriorAlgebra.ι ℂ (Finsupp.single i (1:ℂ))) ∘ w.get)=_
    rw [←List.map_ofFn,hl]
  change (List.ofFn (fun i:Fin w.length=>ExteriorAlgebra.ι ℂ
    ((Finsupp.basisSingleOne (R:=ℂ) (ι:=O)) (w.get i)))).prod=_
  simpa only [Finsupp.coe_basisSingleOne,Function.comp_def] using congrArg List.prod hm

theorem actualOutputBasisSortedWord432 (I:Finset O):
    actualOutputBasis (O:=O) I=
      actualExteriorVectorWord432 (I.sort.map (fun i=>(Finsupp.single i 1:V))):=by
  classical
  have h:=actualSortedOutputBasisVectorWord432 I.sort (Finset.sortedLT_sort I).pairwise
  simpa using h


end Step17Source.Occupied.HardTwo

namespace ActualOldNativeBareTest432
open Step17Source.Occupied.HardTwo XuGap.ActualExteriorCoefficientRead851
def character (q : ZMod 4) : ℂ := Complex.I ^ q.val

theorem character_add (p q : ZMod 4) : character (p+q)=character p*character q := by
  have hI : Complex.I ^ 4 = 1 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,Complex.I_sq]
    norm_num
  unfold character
  rw [ZMod.val_add,← pow_eq_pow_mod (p.val+q.val) hI,pow_add]

theorem character_inj : Function.Injective character := by
  intro p q h
  have hp : p.val=0 ∨ p.val=1 ∨ p.val=2 ∨ p.val=3 := by
    have hh:=ZMod.val_lt p
    omega
  have hq : q.val=0 ∨ q.val=1 ∨ q.val=2 ∨ q.val=3 := by
    have hh:=ZMod.val_lt q
    omega
  apply ZMod.val_injective 4
  rcases hp with hp|hp|hp|hp <;> rcases hq with hq|hq|hq|hq <;>
    rw [hp,hq] <;> first
    | rfl
    | exfalso
      have hr:=congrArg Complex.re h
      have hi:=congrArg Complex.im h
      first
      | norm_num [character,hp,hq,pow_succ,Complex.mul_re,Complex.mul_im] at hr <;> contradiction
      | norm_num [character,hp,hq,pow_succ,Complex.mul_re,Complex.mul_im] at hi <;> contradiction

variable {O : Type} [Fintype O] [LinearOrder O]
variable {k : ℕ}
local notation "V" => (O→₀ℂ)
local notation "Ext" => ExteriorAlgebra ℂ V
def diagonal {A : Type} (q : A → ZMod 4) : (A→₀ℂ) →ₗ[ℂ] (A→₀ℂ) :=
  (Finsupp.basisSingleOne (R:=ℂ) (ι:=A)).constr ℂ
    (fun i => character (q i) • Finsupp.single i 1)

theorem diagonal_basis {A : Type} (q : A → ZMod 4) (i : A) :
    diagonal q (Finsupp.single i 1) = character (q i) • Finsupp.single i 1 := by
  unfold diagonal
  simpa only [Finsupp.coe_basisSingleOne] using
    (Module.Basis.constr_basis (Finsupp.basisSingleOne (R:=ℂ) (ι:=A)) ℂ
      (fun i=>character (q i) • Finsupp.single i 1) i)

theorem diagonal_word (q : O → ZMod 4) (w : List O) :
    ExteriorAlgebra.map (diagonal q)
      (actualExteriorVectorWord432 (w.map (fun i=>Finsupp.single i (1:ℂ)))) =
      character ((w.map q).sum) •
      actualExteriorVectorWord432 (w.map (fun i=>Finsupp.single i (1:ℂ))) := by
  induction w with
  | nil => simp [actualExteriorVectorWord432,character]
  | cons i w ih =>
    simp only [List.map_cons,actualExteriorVectorWord432,List.prod_cons,List.sum_cons,map_mul,
      ExteriorAlgebra.map_apply_ι,diagonal_basis,map_smul,character_add] at ih ⊢
    rw [ih,smul_mul_assoc,mul_smul_comm,smul_smul]

theorem diagonal_outputBasis (q : O → ZMod 4) (o : Finset O) :
    ExteriorAlgebra.map (diagonal q) (actualOutputBasis o) =
      character (∑ i∈o,q i) • actualOutputBasis o := by
  rw [actualOutputBasisSortedWord432, diagonal_word]
  rw [← List.sum_toFinset q (Finset.sort_nodup o (· ≤ ·))]
  simp

theorem diagonal_coefficient (q : O → ZMod 4) (F : Ext) (o : Finset O) :
    actualOutputCoefficient o (ExteriorAlgebra.map (diagonal q) F) =
       character (∑ i∈o,q i) * actualOutputCoefficient o F := by
  classical
  conv_lhs => rw [← (actualOutputBasis (O:=O)).sum_repr F]
  simp only [map_sum,map_smul,diagonal_outputBasis,actualOutputCoefficient,
    smul_eq_mul,Module.Basis.coord_apply,Module.Basis.repr_self]
  rw [Finset.sum_eq_single o]
  · simp [mul_comm]
  · intro b hb hne
    simp [Finsupp.single_apply,hne,Ne.symm hne]
  · simp

theorem testDiagonal (q : O → ZMod 4) (r : Fin k → ZMod 4)
    (f : Fin k → O → ℂ) (h : ∀ j o, q o ≠ r j → f j o = 0) :
    (testLinear f).comp (diagonal q) = (diagonal r).comp (testLinear f) := by
  apply (Finsupp.basisSingleOne (R:=ℂ) (ι:=O)).ext
  intro o
  simp only [Finsupp.coe_basisSingleOne,LinearMap.comp_apply,diagonal_basis,
    map_smul,testLinear_basis,testVector,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_smul,smul_smul]
  by_cases he : q o = r j
  · rw [he,mul_comm]
  · simp [h j o he]

theorem testRead_charge (q : O → ZMod 4) (r : Fin k → ZMod 4)
    (f : Fin k → O → ℂ) (h : ∀ j o, q o ≠ r j → f j o = 0)
    (o : Finset O) (hn : testRead f (actualOutputBasis o) ≠ 0) :
    (∑ i∈o,q i) = ∑ j,r j := by
  have he := congrArg (fun F => F (actualOutputBasis o))
    (congrArg ExteriorAlgebra.map (testDiagonal q r f h))
  rw [← ExteriorAlgebra.map_comp_map,← ExteriorAlgebra.map_comp_map] at he
  have hc:=congrArg (actualOutputCoefficient (Finset.univ : Finset (Fin k))) he
  change actualOutputCoefficient Finset.univ
    (testExterior f (ExteriorAlgebra.map (diagonal q) (actualOutputBasis o))) =
    actualOutputCoefficient Finset.univ
      (ExteriorAlgebra.map (diagonal r) (testExterior f (actualOutputBasis o))) at hc
  rw [diagonal_outputBasis,map_smul,map_smul,smul_eq_mul,diagonal_coefficient] at hc
  change character (∑ i∈o,q i) * testRead f (actualOutputBasis o) =
    character (∑ j,r j) * testRead f (actualOutputBasis o) at hc
  exact character_inj (mul_right_cancel₀ hn hc)

end ActualOldNativeBareTest432
#print axioms ActualOldNativeBareTest432.character_add
#print axioms ActualOldNativeBareTest432.character_inj
#print axioms ActualOldNativeBareTest432.diagonal_outputBasis
#print axioms ActualOldNativeBareTest432.diagonal_coefficient
#print axioms ActualOldNativeBareTest432.testDiagonal
#print axioms ActualOldNativeBareTest432.testRead_charge

namespace ActualOldNativeBareTest432
open scoped BigOperators Matrix
open XuGap.ActualExteriorCoefficientRead851

def signedCharge {S : Type} : Sum S S → ZMod 4
  | .inl _ => 1
  | .inr _ => -1

def spinCharge (s : Fin 4) : ZMod 4 := if s.val < 2 then 1 else -1

variable {S : Type} [Fintype S] [LinearOrder (Sum S S)]
variable (spin : S → Fin 4)
variable {k : ℕ}

def rawTest (Pplus J Pminus : Matrix S S ℂ) (i : S) (o : Sum S S) : ℂ :=
  match o with
  | .inl j => ((Pplus*J)ᵀ) j i
  | .inr j => Pminus i j

theorem rawTest_wrong (Pplus J Pminus : Matrix S S ℂ)
    (hp : ∀ i j, ¬ (spin i).val<2 → Pplus i j=0)
    (hm : ∀ i j, (spin i).val<2 → Pminus i j=0)
    (i : S) (o : Sum S S) (h : signedCharge o ≠ spinCharge (spin i)) :
    rawTest Pplus J Pminus i o=0 := by
  cases o with
  | inl j =>
      have hi : ¬ (spin i).val<2 := by
        intro he
        exact h (by simp [signedCharge,spinCharge,he])
      simp only [rawTest,Matrix.transpose_apply,Matrix.mul_apply]
      exact Finset.sum_eq_zero (fun a _=>by rw [hp i a hi,zero_mul])
  | inr j =>
      have hi : (spin i).val<2 := by
        by_contra he
        exact h (by simp [signedCharge,spinCharge,he])
      exact hm i j hi

def atomTest (Pplus J Pminus : Matrix S S ℂ)
    (φ : Fin k → S → ℂ) (p : Fin k) (o : Sum S S) : ℂ :=
  ∑ i, φ p i * rawTest Pplus J Pminus i o

theorem atomTest_wrong (Pplus J Pminus : Matrix S S ℂ)
    (hp : ∀ i j, ¬ (spin i).val<2 → Pplus i j=0)
    (hm : ∀ i j, (spin i).val<2 → Pminus i j=0)
    (testSpin : Fin k → Fin 4) (φ : Fin k → S → ℂ)
    (hφ : ∀ p i, φ p i ≠ 0 → spin i = testSpin p)
    (p : Fin k) (o : Sum S S) (h : signedCharge o ≠ spinCharge (testSpin p)) :
    atomTest Pplus J Pminus φ p o = 0 := by
  unfold atomTest
  apply Finset.sum_eq_zero
  intro i _
  by_cases he : φ p i = 0
  · simp [he]
  · rw [rawTest_wrong spin Pplus J Pminus hp hm i o (by rwa [hφ p i he]),mul_zero]

theorem actualBareMarkedCoefficientMismatch (Pplus J Pminus : Matrix S S ℂ)
    (hp : ∀ i j, ¬ (spin i).val<2 → Pplus i j=0)
    (hm : ∀ i j, (spin i).val<2 → Pminus i j=0)
    (testSpin : Fin k → Fin 4) (φ : Fin k → S → ℂ)
    (hφ : ∀ p i, φ p i ≠ 0 → spin i = testSpin p)
    (F : ExteriorAlgebra ℂ (Sum S S→₀ℂ))
    (q : ZMod 4)
    (hGrade : ∀ o, actualOutputCoefficient o F ≠ 0 → ∑ i∈o,signedCharge i = q)
    (hMismatch : q ≠ ∑ j,spinCharge (testSpin j)) :
    testRead (atomTest Pplus J Pminus φ) F = 0 := by
  rw [testRead_expansion]
  apply Finset.sum_eq_zero
  intro o _
  by_cases he : actualOutputCoefficient o F = 0
  · simp [he]
  · have hpne : testRead (atomTest Pplus J Pminus φ) (actualOutputBasis o) = 0 := by
      by_contra hne
      have hq := testRead_charge signedCharge (fun j=>spinCharge (testSpin j))
        (atomTest Pplus J Pminus φ) (atomTest_wrong spin Pplus J Pminus hp hm testSpin φ hφ) o hne
      exact hMismatch ((hGrade o he).symm.trans hq)
    simp [hpne]

end ActualOldNativeBareTest432
#print axioms ActualOldNativeBareTest432.rawTest_wrong
#print axioms ActualOldNativeBareTest432.atomTest_wrong
#print axioms ActualOldNativeBareTest432.actualBareMarkedCoefficientMismatch

namespace ActualOldNativeBareTest432
open Filter Topology
open scoped BigOperators Matrix
open XuGap.ActualExteriorCoefficientRead851

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {S : Type} [Fintype S] [LinearOrder (Sum S S)] {k : ℕ}

/-- All marked curvature/profile derivatives of the SAME bare physical
coefficient vanish in a mismatched sector. It suffices that the literal
actual charge preservation and own-chiral raw test hold on the same
neighborhood. The test matrix, test scalar and full physical bank may
vary there; no differentiation of a selection rule is made. -/
theorem actualBareMarkedPhysicalJetMismatch
    (spin : S → Fin 4) (testSpin : Fin k → Fin 4)
    (Pplus J Pminus : X → Matrix S S ℂ)
    (φ : X → Fin k → S → ℂ)
    (F : X → ExteriorAlgebra ℂ (Sum S S→₀ℂ)) (norm : X → ℂ)
    (q : ZMod 4) (m : ℕ) (x : X) (v : Fin m → X)
    (h : ∀ᶠ z in 𝓝 x,
      (∀ i j, ¬ (spin i).val<2 → Pplus z i j=0) ∧
      (∀ i j, (spin i).val<2 → Pminus z i j=0) ∧
      (∀ p i, φ z p i ≠ 0 → spin i = testSpin p) ∧
      (∀ o, actualOutputCoefficient o (F z) ≠ 0 → ∑ i∈o,signedCharge i=q))
    (hMismatch : q ≠ ∑ j,spinCharge (testSpin j)) :
    iteratedFDeriv ℝ m
      (fun z=>norm z * testRead (atomTest (Pplus z) (J z) (Pminus z) (φ z)) (F z)) x v = 0 := by
  have he : (fun z=>norm z * testRead (atomTest (Pplus z) (J z) (Pminus z) (φ z)) (F z))
      =ᶠ[𝓝 x] (fun _=>(0:ℂ)) := by
    filter_upwards [h] with z hz
    rw [actualBareMarkedCoefficientMismatch spin (Pplus z) (J z) (Pminus z)
      hz.1 hz.2.1 testSpin (φ z) hz.2.2.1 (F z) q hz.2.2.2 hMismatch,mul_zero]
  have hDerivative := (he.iteratedFDeriv ℝ m).self_of_nhds
  rw [hDerivative]
  simp

end ActualOldNativeBareTest432
#print axioms ActualOldNativeBareTest432.actualBareMarkedPhysicalJetMismatch

/-! Exact target ReadingFit Degree/Letters and LatticeCharacter.Raw
atom and phase declarations extracted unchanged for this minimal
native physical sample leaf. Do not coimport defining modules. -/
namespace LatticeCharacter
def spinPhase (a : Fin 4) : ℂ := if a.val < 2 then Complex.I else -Complex.I
end LatticeCharacter
namespace ReadingFit
abbrev Multi := Fin 4 → ℕ
abbrev Spin := Fin 4
abbrev Atom := Multi × Spin × Fin 3
abbrev Word := List Atom
open LatticeCharacter (spinPhase)
def phase (l : Word) := (l.map fun p => spinPhase p.2.1).prod
end ReadingFit

namespace ActualOldNativeBareTest432
open Filter Topology
open scoped BigOperators
open XuGap.ActualExteriorCoefficientRead851

theorem spinPhase_char (a : Fin 4) :
    LatticeCharacter.spinPhase a = character (spinCharge a) := by
  by_cases h:a.val<2
  · simp [LatticeCharacter.spinPhase,spinCharge,character,h,
      show (1:ZMod 4).val=1 by decide]
  · simp [LatticeCharacter.spinPhase,spinCharge,character,h,
      show (-1:ZMod 4).val=3 by decide,pow_succ,Complex.I_sq]

theorem readingFit_phase_char (l : ReadingFit.Word) :
    ReadingFit.phase l = character (∑ j : Fin l.length, spinCharge (l.get j).2.1) := by
  induction l with
  | nil => simp [ReadingFit.phase,character]
  | cons p l ih =>
      change ReadingFit.phase (p::l) =
        character (∑ j : Fin (l.length+1), spinCharge ((p::l).get j).2.1)
      rw [Fin.sum_univ_succ, character_add]
      simp only [ReadingFit.phase,List.map_cons,List.prod_cons,List.get_cons_zero,List.get_cons_succ]
      rw [← spinPhase_char]
      congr 1 <;> simpa [ReadingFit.phase] using ih

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {S : Type} [Fintype S] [LinearOrder (Sum S S)]

/-- The literal actual retained ReadingFit physical word phase mismatch
kills every fixed original mixed curvature/profile derivative of the
same marked exterior bank. This is exactly the numerical zero needed
by native VisibleFlow.pass_zero, not a projected-reading commutator. -/
theorem actualBarePhysicalJetVisibleMismatch
    (spin : S → Fin 4) (l : ReadingFit.Word)
    (Pplus J Pminus : X → Matrix S S ℂ)
    (φ : X → Fin l.length → S → ℂ)
    (F : X → ExteriorAlgebra ℂ (Sum S S→₀ℂ)) (norm : X → ℂ)
    (q : ZMod 4) (m : ℕ) (x : X) (v : Fin m → X)
    (h : ∀ᶠ z in 𝓝 x,
      (∀ i j, ¬ (spin i).val<2 → Pplus z i j=0) ∧
      (∀ i j, (spin i).val<2 → Pminus z i j=0) ∧
      (∀ p i, φ z p i ≠ 0 → spin i = (l.get p).2.1) ∧
      (∀ o, actualOutputCoefficient o (F z) ≠ 0 → ∑ i∈o,signedCharge i=q))
    (hMismatch : character q ≠ ReadingFit.phase l) :
    iteratedFDeriv ℝ m
      (fun z=>norm z * testRead (atomTest (Pplus z) (J z) (Pminus z) (φ z)) (F z)) x v = 0 := by
  apply actualBareMarkedPhysicalJetMismatch spin (fun j=>(l.get j).2.1)
    Pplus J Pminus φ F norm q m x v h
  intro he
  exact hMismatch (by rw [readingFit_phase_char,he])

end ActualOldNativeBareTest432
#print axioms ActualOldNativeBareTest432.spinPhase_char
#print axioms ActualOldNativeBareTest432.readingFit_phase_char
#print axioms ActualOldNativeBareTest432.actualBarePhysicalJetVisibleMismatch
