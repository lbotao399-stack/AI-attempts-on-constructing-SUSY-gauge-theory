import SectorGap.SpinLabels
import SectorGap.Reference

/-!
# The two-point Wick matrix in the lattice convention

At negative time displacement and unit distance the real spin matrix
in the chosen normalization is gammaSpin 3 times chargeSpin. Changing
its overall sign has no effect on this two-bilinear value. We use the
same exterior square, spin pair order and colour factor as Nonfree.
-/

noncomputable section
open LatticeGap LatticeDag.Symmetry XuGap.ActualFiniteSU2OverlapU01

namespace SectorGap.Point.Spin

def k : Exact := fun i j => -spinTable 3 i j

theorem kernel : lift k = (gammaSpin 3 * chargeSpin) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [lift,k,spinTable,GaussianInt.toComplex_def,Matrix.mul_apply,Fin.sum_univ_four,
      gammaSpin,chargeSpin,spinJ,gradingSpin]

theorem skew : ∀ a i j, row a i j = -row a j i := by decide

def unit (a p : Fin 6) := row a (spinPair p).1 (spinPair p).2

def exterior (p q : Fin 6) :=
  k (spinPair p).1 (spinPair q).1 * k (spinPair p).2 (spinPair q).2 -
  k (spinPair p).1 (spinPair q).2 * k (spinPair p).2 (spinPair q).1

def exactWick (a b : Fin 6) : GaussianInt :=
  -3 * ∑ p, ∑ q, unit a p * exterior p q * unit b q

def diag : Fin 6 → GaussianInt := ![3,3,6,-6,-6,-6]

set_option maxHeartbeats 4000000 in
theorem fixed : ∀ a b, exactWick a b = if other a = b then diag a else 0 := by decide

def z (a p : Fin 6) := lift (row a) (spinPair p).1 (spinPair p).2

theorem wick (a b : Fin 6) :
    -3 * (∑ p, ∑ q, z a p * wedge (gammaSpin 3 * chargeSpin) p q * z b q) =
      Reference.matrix a b := by
  have x (p q : Fin 6) : GaussianInt.toComplex (exterior p q) =
      wedge (gammaSpin 3 * chargeSpin) p q := by
    rw [← kernel]
    simp only [exterior,wedge,lift,map_sub,map_mul]
  have h := congrArg GaussianInt.toComplex (fixed a b)
  simp only [exactWick,map_mul,map_neg,map_ofNat,map_sum,x,apply_ite GaussianInt.toComplex,map_zero] at h
  change -3 * (∑ p, ∑ q, GaussianInt.toComplex (unit a p) *
    wedge (gammaSpin 3 * chargeSpin) p q * GaussianInt.toComplex (unit b q)) = _
  rw [h,Reference.matrix,Matrix.diagonal_mul]
  have d : GaussianInt.toComplex (diag a) = (![3,3,6,-6,-6,-6] : Fin 6 → ℂ) a := by
    fin_cases a <;> simp [diag,map_ofNat]
  have e : other a = Equiv.swap (0 : Fin 6) 1 a := by
    fin_cases a <;> simp [other,Equiv.swap_apply_def]
  rw [d,e]
  simp [Reference.swap,Equiv.Perm.permMatrix,PEquiv.toMatrix_apply,eq_comm]

/-- Real rescalings, including those that absorb the finite mass and
axial factors in the two-point running formulas. -/
def fields (massScale axialScale : ℝ) (a : Fin 6) :=
  ((if a.val < 2 then massScale else axialScale : ℝ) : ℂ) • names a

theorem valid (m v : ℝ) : Point.valid (fields m v) Reference.matrix :=
  ⟨fun a => Submodule.smul_mem _ _ (dim a),
    by rw [Reference.determinant]; norm_num,Reference.block⟩

theorem star (m v : ℝ) (a : Fin 6) :
    LatticeDag.NameList.ρ (fields m v a) =
      GaussianInt.toComplex (orientation a) • fields m v (other a) := by
  unfold fields
  rw [map_smulₛₗ,starRingEnd_apply,Complex.star_def,Complex.conj_ofReal,reflection]
  have e : (other a).val < 2 ↔ a.val < 2 := by
    exact (show ∀ i, (other i).val < 2 ↔ i.val < 2 by decide) a
  simp only [e]
  exact smul_comm _ _ _

end SectorGap.Point.Spin

#print axioms SectorGap.Point.Spin.kernel
#print axioms SectorGap.Point.Spin.skew
#print axioms SectorGap.Point.Spin.fixed
#print axioms SectorGap.Point.Spin.wick
#print axioms SectorGap.Point.Spin.valid
#print axioms SectorGap.Point.Spin.star
