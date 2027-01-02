import SelectedSector.WordWindow
import SelectedSector.Folded
import SelectedSector.SignedProbes

/-! A finite combination of *literal* compact words. The polynomial
is specified before any state is applied. Equality of actions alone
would allow cancellations that need not hold at a finite regulator. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {ι : Type} {F : ContinuumFields S.resolution ι}

abbrev PolynomialWords (F : ContinuumFields S.resolution ι) :=
  List (ActualGroundAtom F) →₀ ℂ

def evaluateWords (F : ContinuumFields S.resolution ι) :
    PolynomialWords F →ₗ[ℂ] Module.End ℂ S.resolution.smooth :=
  Finsupp.linearCombination ℂ actualGroundAtomAct

def exactWords (a : PolynomialWords F) (A : CoreField S.resolution.smooth) : Prop :=
  evaluateWords F a = A.act

variable {a b : PolynomialWords F} {A D : CoreField S.resolution.smooth}

theorem exactWords.plus (u : exactWords a A) (v : exactWords b D) :
    exactWords (a+b) (A.plus D) := by
  rw [exactWords,map_add,u,v]
  rfl

theorem exactWords.scale (u : exactWords a A) (c : ℂ) :
    exactWords (c • a) (A.scaled c) := by
  rw [exactWords,map_smul,u]
  rfl

theorem exactWords.act (u : exactWords a A) (y : List (ActualGroundAtom F)) :
    (A.act (smoothWord y):H) = ∑ l ∈ a.support, a l • value F (l++y) := by
  rw [← u]
  simp only [evaluateWords,Finsupp.linearCombination_apply,Finsupp.sum,LinearMap.sum_apply,
    LinearMap.smul_apply,Submodule.coe_sum,Submodule.coe_smul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [←smoothWord_read]
  unfold smoothWord
  rw [actualGroundAtomAct_append]
  rfl

variable {W : Type}
    (G : ContinuumFields S.resolution (Bool × W))
    {σ : ℝ} (hσ : 0 < σ)

def bumpLetter (i : Bool × W) (j : ℕ) : ActualGroundAtom G :=
  ⟨i,spacetimeBump (shortBump hσ j),spacetimeBump_compact _⟩

def originList (w : W) (j : ℕ) : PolynomialWords G :=
  Finsupp.single [bumpLetter G hσ (false,w) j] 1 +
  Finsupp.single [bumpLetter G hσ (true,w) j] 1

theorem originList.exact (w : W) (j : ℕ) :
    exactWords (originList G hσ w j) (originProbe G w hσ j) := by
  simp only [exactWords,originList,evaluateWords,map_add,Finsupp.linearCombination_single,
    one_smul,actualGroundAtomAct_cons,actualGroundAtomAct_nil,mul_one]
  rfl

def orderedList (u w : W) (x y : Spatial) (j : ℕ) : PolynomialWords G :=
  let f := fun p q => Finsupp.single
    [(bumpLetter G hσ (p,u) j).shift (spaceVector x),
     (bumpLetter G hσ (q,w) j).shift (spaceVector y)] (1:ℂ)
  (f false false + f false true) + (f true false + f true true)

theorem orderedList.exact (u w : W) (x y : Spatial) (j : ℕ) :
    exactWords (orderedList G hσ u w x y j) (orderedProbe G u w x y hσ j) := by
  simp only [exactWords,orderedList,evaluateWords,map_add,Finsupp.linearCombination_single,
    one_smul,actualGroundAtomAct_cons,actualGroundAtomAct_nil,mul_one]
  rfl

#print axioms XuGap.SelectedSector.PolynomialWords
#print axioms XuGap.SelectedSector.evaluateWords
#print axioms XuGap.SelectedSector.exactWords
#print axioms XuGap.SelectedSector.exactWords.plus
#print axioms XuGap.SelectedSector.exactWords.scale
#print axioms XuGap.SelectedSector.exactWords.act
#print axioms XuGap.SelectedSector.bumpLetter
#print axioms XuGap.SelectedSector.originList
#print axioms XuGap.SelectedSector.originList.exact
#print axioms XuGap.SelectedSector.orderedList
#print axioms XuGap.SelectedSector.orderedList.exact
end XuGap.SelectedSector
