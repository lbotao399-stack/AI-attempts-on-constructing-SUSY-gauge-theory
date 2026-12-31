import SectorGap.DipoleWeight

/-!
# The scalar and the axial vector from the same three planes

The rotation comparison in degrees at most seven rules out
aliasing of the diagonal torus weights. No unbounded representation
is interpolated from a finite set.
-/

noncomputable section
open scoped Kronecker
open Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi LatticeDag LatticeDag.FieldNodes
open Recon.Quarter
namespace SectorGap.Dipole

abbrev PairIndex := Fin 2 × Fin 2

def axialMat (g : SL2 × SL2) : Matrix PairIndex PairIndex ℂ :=
  (g.1⁻¹).1 ⊗ₖ (g.2⁻¹).1

theorem axial_one : axialMat 1 = 1 := by simp [axialMat]

theorem axial_mul (g h : SL2 × SL2) : axialMat (g * h) = axialMat h * axialMat g := by
  simp only [axialMat,Prod.fst_mul,Prod.snd_mul,_root_.mul_inv_rev,SpecialLinearGroup.coe_mul,
    Matrix.mul_kronecker_mul]

theorem axial_dg (z w : ℂˣ) (i j : PairIndex) :
    axialMat (Sl2.dg z, Sl2.dg w) i j =
      if i = j then ((z ^ sgn i.1 * w ^ sgn i.2 : ℂˣ) : ℂ) else 0 := by
  obtain ⟨a,b⟩ := i
  obtain ⟨c,d⟩ := j
  simp only [axialMat,Matrix.kronecker_apply,dg_inv,Prod.mk.injEq]
  by_cases h : a = c <;> by_cases l : b = d <;> simp [h,l]

variable {T : Theory}

theorem scalar_all (ro : LabelRotations T) (f : ChargeSquare.RotationData T)
    (dim : T.φ ∈ T.dim 7) (h : ∀ p, T.rot (planes p) T.φ = T.φ) : ∀ g, T.rot g T.φ = T.φ := by
  have u := three_planes (ι := Fin 1) T ro f (fun _ => 1) rfl (fun _ _ => by simp)
    (fun _ => T.φ) (fun _ => dim) (fun _ => 0) (fun _ => 0)
    (by simp) (by intro z w i; fin_cases i; simp [Matrix.one_apply])
    (by intro p i; fin_cases i; simp [Matrix.one_apply,h])
  exact fun g => by simpa [Matrix.one_apply] using u g 0

def axial (T : Theory) (i : PairIndex) : T.L := T.bi T.R i.1 i.2

def axialAt (T : Theory) (g : SL2 × SL2) : Prop :=
  ∀ i, T.rot g (axial T i) = ∑ j, axialMat g i j • axial T j

theorem axial_all (ro : LabelRotations T) (f : ChargeSquare.RotationData T)
    (dim : ∀ μ, T.R μ ∈ T.dim 7) (h : ∀ p, axialAt T (planes p)) : ∀ g, axialAt T g := by
  refine three_planes T ro f axialMat axial_one axial_mul (axial T)
    (fun i => LatticeDag.Charges.bi_mem _ dim _ _) (fun i => sgn i.1) (fun i => sgn i.2) ?_ ?_ h
  · rintro ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> simp [sgn]
  intro z w i
  simp only [axial_dg,ite_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,if_true]

theorem axial_formula (T : Theory) (g : SL2 × SL2) :
    axialAt T g ↔ ∀ α β, T.rot g (T.bi T.R α β) =
      ∑ α', ∑ β', ((g.1⁻¹).1 α α' * (g.2⁻¹).1 β β') • T.bi T.R α' β' := by
  constructor
  · intro h α β
    simpa only [axial,Fintype.sum_prod_type,axialMat,Matrix.kronecker_apply] using h (α,β)
  · rintro h ⟨α,β⟩
    simpa only [axial,Fintype.sum_prod_type,axialMat,Matrix.kronecker_apply] using h α β

end SectorGap.Dipole

#print axioms SectorGap.Dipole.axial_one
#print axioms SectorGap.Dipole.axial_mul
#print axioms SectorGap.Dipole.axial_dg
#print axioms SectorGap.Dipole.scalar_all
#print axioms SectorGap.Dipole.axial_all
#print axioms SectorGap.Dipole.axial_formula
