import SelectedSector.SymmetricLift
import SelectedSector.WeightCost

/-! An algebraically faithful choice at every cutoff. This addresses
the coefficient constraints only. No continuum bounds are inferred. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open LatticeGap LatticeDag.Symmetry LatticeDag.OneMap

variable {tr : Trajectory} {Z : ℕ → ℕ → ℝ} {M : Label →ₗ[ℂ] Raw}

def SymmetricLift.fields (s : SymmetricLift M) (h : Subpower tr Z) : Renormalization tr where
  ren i N := (Finsupp.lsingle []) ∘ₗ ((Z i N : ℂ) • M)
  ren_dim i N n V hV γ := (h.good (s.degree n V hV)).1 i N γ
  ren_bound n V hV := (h.good (s.degree n V hV)).2

theorem SymmetricLift.coefficients (s : SymmetricLift M) (h : Subpower tr Z)
    (i N : ℕ) (V : Label) :
    (s.fields h).ren i N V = Finsupp.single [] ((Z i N : ℂ) • M V) := rfl

theorem SymmetricLift.readback (s : SymmetricLift M) (h : Subpower tr Z)
    (i N : ℕ) (V : Label) :
    classicalZero.mkQ ((s.fields h).ren i N V []) = (Z i N : ℂ) • V.val := by
  rw [s.coefficients,Finsupp.single_eq_same,map_smul,s.right]

theorem SymmetricLift.faithful (s : SymmetricLift M) (h : Subpower tr Z)
    {i N : ℕ} (hZ : 0 < Z i N) :
    Function.Injective ((s.fields h).ren i N) := by
  intro V W e
  have a := s.readback h i N V
  rw [e,s.readback] at a
  exact Subtype.ext (smul_right_injective _ (Complex.ofReal_ne_zero.mpr hZ.ne') a.symm)

theorem SymmetricLift.covariant (s : SymmetricLift M) (h : Subpower tr Z) :
    Covariant (s.fields h) := by
  constructor
  · intro μ V
    funext i N
    ext1 γ
    rw [frefl_apply]
    change (s.fields h).ren i N (lrefl μ V) γ =
      LatticeDag.Symmetry.sign μ γ • refl μ ((s.fields h).ren i N V γ)
    rw [s.coefficients,s.coefficients]
    by_cases e : γ = []
    · subst γ
      rw [Finsupp.single_eq_same,Finsupp.single_eq_same,s.reflection,LinearMap.map_smulₛₗ]
      simp [LatticeDag.Symmetry.sign]
    · rw [Finsupp.single_eq_of_ne (Ne.symm e),Finsupp.single_eq_of_ne (Ne.symm e),map_zero,smul_zero]
  · intro V
    funext i N
    ext1 γ
    rw [fpar_apply]
    change (s.fields h).ren i N (lpar V) γ = par ((s.fields h).ren i N V γ)
    rw [s.coefficients,s.coefficients]
    by_cases e : γ = []
    · subst γ
      rw [Finsupp.single_eq_same,Finsupp.single_eq_same,s.parity,map_smul]
    · rw [Finsupp.single_eq_of_ne (Ne.symm e),Finsupp.single_eq_of_ne (Ne.symm e),map_zero]

#print axioms XuGap.SelectedSector.SymmetricLift.fields
#print axioms XuGap.SelectedSector.SymmetricLift.coefficients
#print axioms XuGap.SelectedSector.SymmetricLift.readback
#print axioms XuGap.SelectedSector.SymmetricLift.faithful
#print axioms XuGap.SelectedSector.SymmetricLift.covariant
end XuGap.SelectedSector
