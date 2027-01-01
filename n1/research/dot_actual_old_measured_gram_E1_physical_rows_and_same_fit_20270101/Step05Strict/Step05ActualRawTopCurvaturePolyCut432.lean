import Step05ActualRawTopQuaternionProducts432
import Mathlib.RingTheory.MvPolynomial.Homogeneous

noncomputable section
namespace Step17Source.Occupied.Marked
open MvPolynomial
open scoped BigOperators
variable {P:Type*}

/-- Actual short top uses degree 4. Intermediate products
are truncated without changing any retained coefficient. -/
def rawTopPolyCut432 (p:MvPolynomial P ℝ):MvPolynomial P ℝ:=
  ∑ n∈Finset.range 5,homogeneousComponent n p

theorem rawTopPolyCutCoeff432 (p:MvPolynomial P ℝ)(d:P→₀ℕ):
    coeff d (rawTopPolyCut432 p)=if d.degree≤4 then coeff d p else 0:=by
  classical
  unfold rawTopPolyCut432
  rw [coeff_sum]
  simp only [coeff_homogeneousComponent]
  by_cases hd:d.degree≤4
  · rw [if_pos hd]
    rw [Finset.sum_eq_single d.degree]
    · simp
    · intro b hb hne
      simp [Ne.symm hne]
    · intro hn
      exact False.elim (hn (Finset.mem_range.mpr (by omega)))
  · rw [if_neg hd]
    apply Finset.sum_eq_zero
    intro b hb
    have hne:d.degree≠b:=by
      intro h
      have hb':b<5:=Finset.mem_range.mp hb
      omega
    simp [hne]

theorem rawTopPolyProductCoeff432 (p q:MvPolynomial P ℝ)(d:P→₀ℕ)
    (hd:d.degree≤4):
    coeff d (rawTopPolyCut432 p*rawTopPolyCut432 q)=coeff d (p*q):=by
  classical
  rw [coeff_mul,coeff_mul]
  apply Finset.sum_congr rfl
  intro z hz
  have hsum:z.1+z.2=d:=Finset.mem_antidiagonal.mp hz
  have hdeg:z.1.degree+z.2.degree=d.degree:=by
    rw [←map_add,hsum]
  rw [rawTopPolyCutCoeff432,rawTopPolyCutCoeff432,
    if_pos (by omega : z.1.degree≤4),if_pos (by omega : z.2.degree≤4)]

theorem rawTopPolyCutProduct432 (p q:MvPolynomial P ℝ):
    rawTopPolyCut432 (rawTopPolyCut432 p*rawTopPolyCut432 q)=rawTopPolyCut432 (p*q):=by
  ext d
  rw [rawTopPolyCutCoeff432,rawTopPolyCutCoeff432]
  split
  · exact rawTopPolyProductCoeff432 _ _ _ (by assumption)
  · rfl

def rawTopQuatPolyCut432 (a:RawTopQuat432 (MvPolynomial P ℝ)):
    RawTopQuat432 (MvPolynomial P ℝ):=
  ⟨rawTopPolyCut432 a.scalar,fun i=>rawTopPolyCut432 (a.v i)⟩

/-- Actual ordered quaternion product with cut after each
multiplication, rather than expanding all long products. -/
def rawTopQuatPolyCutProd432 (l:List (RawTopQuat432 (MvPolynomial P ℝ))):
    RawTopQuat432 (MvPolynomial P ℝ):=
  l.foldr (fun a b=>rawTopQuatPolyCut432 (rawTopQuatMul432 a b)) ⟨1,fun _=>0⟩

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopPolyCutCoeff432
#print axioms Step17Source.Occupied.Marked.rawTopPolyCutProduct432
