import MassLift.Words

/-! Identify the raw bilinear before subtracting its mean. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit LatticeDag.Compact
open XuGap.ActualFiniteSU2OverlapU01
variable {tr : Trajectory}
open LatticeGap.Xi (Auxiliary SepA tests corrA plusRaw plusSmear plusA PlusInA)
open LatticeDag.Xi (Tiny MassZero corr0 field0 PlusIn0 tiny_of_iterLim)
variable {P : Programme} {X : Auxiliary P} {D : Notes P.tr}
/-- A test on coefficients before taking any integrals. -/
def Represents (X : Auxiliary P) (v : ℕ → ℕ → Label) : Prop :=
  ∀ᶠ i in atTop, ∀ᶠ N in atTop,
    P.R.ren i N (v i N) = OneMap.plusFam X.Z i N ∧
    X.R0.ren i N (v i N) = OneMap.plusFam X.Z i N

theorem bare (X : Auxiliary P) (R : Renormalization P.tr) {V : Label} {i N : ℕ}
    (h : R.ren i N V = OneMap.plusFam X.Z i N) (f : Test) :
    R.smear i N V f = plusSmear X i N f := by
  funext U
  simp only [Renormalization.smear, h, OneMap.plusFam, plusSmear, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finsupp.sum_single_index (by simp), map_smul, smul_comm (X.Z i N : ℂ),
    smul_comm (X.Z i N : ℂ)]
  rfl

/-- The two centered insertions. Each side subtracts its own one-point function. -/
def plus0 (X : Auxiliary P) (i N : ℕ) (f : Test) (U : Config (P.tr.size i N)) :
    Obs (P.tr.size i N) :=
  plusSmear X i N f U -
    algebraMap ℂ _ (expect (P.tr.β i N) 0 (plusSmear X i N f))

def insert0 (X : Auxiliary P) (f : Test) (l : Word) (i N : ℕ) : ℂ :=
  expect (P.tr.β i N) 0 fun U =>
    plus0 X i N f U * (l.map fun p => field0 X i N p.1 p.2 U).prod

def insertA (X : Auxiliary P) (f : Test) (l : Word) (i N : ℕ) : ℂ :=
  expect (P.tr.β i N) (P.tr.m i N) fun U =>
    plusA X i N f U * (l.map fun p => P.R.field i N p.1 p.2 U).prod

theorem identify0 (X : Auxiliary P) {V : Label} {i N : ℕ}
    (h : X.R0.ren i N V = OneMap.plusFam X.Z i N) (f : Test) (l : Word) :
    corr0 X i N ((V, f) :: l) = insert0 X f l i N := by
  have e : field0 X i N V f = plus0 X i N f := by
    funext U
    rw [field0, bare X X.R0 h]
    rfl
  simp only [corr0, List.map_cons, List.prod_cons, e, insert0]

theorem identifyA (X : Auxiliary P) {V : Label} {i N : ℕ}
    (h : P.R.ren i N V = OneMap.plusFam X.Z i N) (f : Test) (l : Word) :
    corrA P.R i N ((V, f) :: l) = insertA X f l i N := by
  have e : P.R.field i N V f = plusA X i N f := by
    funext U
    rw [Renormalization.field, bare X P.R h]
    rfl
  simp only [corrA, List.map_cons, List.prod_cons, e, insertA]

theorem Aligned.insertion (a : Aligned X D) {v : ℕ → ℕ → Label} (hv : Moving v)
    (h : Represents X v) (f : Test) (l : Word) (hf : SepA (f :: tests l)) :
    Vanish fun i N => insert0 X f l i N - insertA X f l i N := by
  apply (a.head hv f l hf).congr
  filter_upwards [h] with i hi
  filter_upwards [hi] with N hN
  rw [identify0 X hN.2, identifyA X hN.1]

#print axioms MassLift.Represents
#print axioms MassLift.bare
#print axioms MassLift.plus0
#print axioms MassLift.insert0
#print axioms MassLift.insertA
#print axioms MassLift.identify0
#print axioms MassLift.identifyA
#print axioms MassLift.Aligned.insertion

end MassLift
end
