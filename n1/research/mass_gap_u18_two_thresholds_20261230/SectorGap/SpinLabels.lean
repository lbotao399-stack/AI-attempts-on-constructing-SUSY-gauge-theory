import LatticeDag.Split.Charges.List
import LatticeGap.Nonfree

/-!
# Six degree-six names in the actual lattice convention

E4 orders the time direction before the three space directions. The
lattice gamma matrices number it last. The orientations and factor
1/2 are the ones in LatticeGap.Xi.plusRaw. In raw words the reflection
is antilinear and reverses the factors, even before the label quotient.
-/

noncomputable section
open scoped ComplexConjugate
open LatticeGap LatticeDag LatticeDag.Symmetry LatticeDag.NameList
open XuGap.ActualFiniteSU2OverlapU01

namespace SectorGap.Point.Spin

abbrev Row := Fin 4 → Fin 4 → ℂ
abbrev Exact := Fin 4 → Fin 4 → GaussianInt

def raw (B : Row) : Raw :=
  (1 / 2 : ℂ) • ∑ α, ∑ β, ∑ a : Fin 3,
    B α β • (FreeAlgebra.ι ℂ (Letter.gluino [] α, a) *
      FreeAlgebra.ι ℂ (Letter.gluino [] β, a))

/-- The colour singlet argument is NameList.plusRaw_dim, with
arbitrary spin coefficients. -/
theorem degree (B : Row) : raw B ∈ polyDim 6 := by
  constructor
  · refine Submodule.smul_mem _ _ (sum_mem fun α _ => sum_mem fun β _ =>
      sum_mem fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_))
    exact ⟨[(.gluino [] α, a), (.gluino [] β, a)], by simp,
      by simp [wordWeight, Letter.weight], by simp [word]⟩
  · intro u
    unfold raw
    simp only [← Finset.smul_sum, map_smul, map_sum (turn u) _ (Finset.univ : Finset (Fin 4)), turn_pair]

def label (B : Row) : Label :=
  ⟨classicalZero.mkQ (raw B), Submodule.mem_iSup_of_mem 6 ⟨_,degree B,rfl⟩⟩

theorem label_scale (B : Row) (z : ℂ) :
    label (fun i j => z * B i j) = z • label B := by
  apply Subtype.ext
  change classicalZero.mkQ (raw _) = z • classicalZero.mkQ (raw B)
  rw [← map_smul]
  apply congrArg
  unfold raw
  simp only [mul_smul, ← Finset.smul_sum]
  exact smul_comm _ _ _

def sg : Fin 4 → GaussianInt := ![-1,1,1,-1]

theorem letter (i : Fin 4) (a : Fin 3) :
    refl 3 (FreeAlgebra.ι ℂ ((.gluino [] i, a) : Factor)) =
      GaussianInt.toComplex (sg i) •
        FreeAlgebra.ι ℂ ((.gluino [] i.rev, a) : Factor) := by
  rw [refl_ι, reflFactor_gluino]
  have e (j) : spinTable 3 i j = if i.rev = j then sg i else 0 := by
    exact (show ∀ k j, spinTable 3 k j = if k.rev = j then sg k else 0 by decide) i j
  simp [phase,sign,spin_table,e,apply_ite GaussianInt.toComplex,ite_smul]

def mirror (B : Row) : Row := fun i j =>
  star (B j.rev i.rev) * GaussianInt.toComplex (sg i.rev) * GaussianInt.toComplex (sg j.rev)

theorem reverse (B : Row) : refl 3 (raw B) = raw (mirror B) := by
  unfold raw
  rw [map_smulₛₗ, starRingEnd_apply, star_div₀, star_one, star_ofNat]
  apply congrArg
  rw [map_sum]
  conv_rhs =>
    rw [Finset.sum_comm, ← Equiv.sum_comp Fin.revPerm]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum]
  conv_rhs => rw [← Equiv.sum_comp Fin.revPerm]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smulₛₗ, starRingEnd_apply, refl_mul, letter, letter, smul_mul_smul_comm,
    smul_smul, ← mul_assoc]
  simp [mirror]

theorem reflect (B : Row) : ρ (label B) = label (mirror B) := by
  apply Subtype.ext
  rw [ρ,lrefl_mk _ _ (raw B) rfl]
  change classicalZero.mkQ (refl 3 (raw B)) = _
  rw [reverse]
  rfl

def axis : Fin 4 → Fin 4 := ![3,0,1,2]

def left : Exact :=
  ![![0,-1,0,0],![1,0,0,0],![0,0,0,0],![0,0,0,0]]

def right : Exact :=
  ![![0,0,0,0],![0,0,0,0],![0,0,0,1],![0,0,-1,0]]

def axial (μ : Fin 4) : Exact := fun i j =>
  spinTable (axis μ) i j * (if j.val < 2 then 1 else -1)

def row : Fin 6 → Exact := ![left,right,axial 0,axial 1,axial 2,axial 3]

def lift (A : Exact) : Row := fun i j => GaussianInt.toComplex (A i j)
def names (a : Fin 6) := label (lift (row a))

theorem dim (a) : names a ∈ Label.dim 6 := ⟨_,degree _,rfl⟩

theorem mass : lift (row 0) = fun i j =>
    (chargeSpin * ((1 / 2 : ℂ) • (1 + gradingSpin))) i j := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [lift,row,left,chargeSpin,spinJ,gradingSpin,Matrix.mul_apply,Fin.sum_univ_four,
      Matrix.one_apply,GaussianInt.toComplex_def] <;> norm_num

theorem plus : names 0 = plusLabel := by
  unfold names
  rw [mass]
  rfl

theorem axial_matrix (μ i j) :
    lift (axial μ) i j = (chargeSpin * gammaSpin (axis μ) * gradingSpin) i j := by
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases j <;> simp [lift,axial,spin_table,gradingSpin]

def other : Fin 6 → Fin 6 := ![1,0,2,3,4,5]
def orientation : Fin 6 → GaussianInt := ![1,1,1,-1,-1,-1]

theorem reflection (a : Fin 6) :
    ρ (names a) = GaussianInt.toComplex (orientation a) • names (other a) := by
  have e : ∀ (a : Fin 6) (i j : Fin 4), star (row a j.rev i.rev) * sg i.rev * sg j.rev =
      orientation a * row (other a) i j := by decide
  unfold names
  rw [reflect, ← label_scale]
  refine congrArg label (funext fun i => funext fun j => ?_)
  simpa only [mirror,lift,map_mul,GaussianInt.toComplex_star] using
    congrArg GaussianInt.toComplex (e a i j)

end SectorGap.Point.Spin

#print axioms SectorGap.Point.Spin.degree
#print axioms SectorGap.Point.Spin.label_scale
#print axioms SectorGap.Point.Spin.reverse
#print axioms SectorGap.Point.Spin.reflect
#print axioms SectorGap.Point.Spin.dim
#print axioms SectorGap.Point.Spin.mass
#print axioms SectorGap.Point.Spin.plus
#print axioms SectorGap.Point.Spin.axial_matrix
#print axioms SectorGap.Point.Spin.reflection
