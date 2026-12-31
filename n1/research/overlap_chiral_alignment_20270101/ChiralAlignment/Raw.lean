import MassScalar.Fixed
import LatticeDag.Renorm

/-! The bare coefficients of both mass names are forced at exact zero mass. All constants are chosen before any selection, with the same real Z from the original periodic auxiliary data. -/

noncomputable section

open Filter Topology Set Function
open Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.FieldNodes LatticeDag.Symmetry LatticeDag.Split
open LatticeDag.NameList LatticeDag.RingSplit Recon.Quarter
open LatticeDag.RingSplit.FreeModel (freeM)
open scoped SchwartzMap ComplexConjugate InnerProductSpace
open MeasureTheory LatticeDag.Action LatticeDag.Charges LatticeDag.WardLabels
open LatticeDag.Flow
open LatticeDag.Xi LatticeDag.Decay
open LatticeDag.OneMap
namespace ChiralAlignment

variable {P : Programme} {X : LatticeGap.Xi.Auxiliary P} {n : Names}
  {D : BoundsSplit.Notes P.tr}

abbrev Coeff := List (Fin 4) →₀ Raw
def here (V : Raw) : Coeff := Finsupp.single [] V

def mate (V : Raw) (d : ℂ) : Raw := d⁻¹ • Symmetry.refl (0 - 1) V

theorem scaled_plus (p : LatticeDag.Xi.PlusName n) (h : OneMap.PlusClause X) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ i N, X.R0.ren i N n.φ = (X.Z i N : ℂ) • here (c • plusRaw) := by
  obtain ⟨a,ha,hp⟩ := p
  obtain ⟨b,hb,V,hV,ex⟩ := h
  let c := a * b⁻¹
  have u : n.φ = c • V := by
    apply Subtype.ext
    rw [hp,Submodule.coe_smul,hV,smul_smul]
    simp [c,mul_assoc,hb]
  refine ⟨c,mul_ne_zero ha (inv_ne_zero hb),fun i N => ?_⟩
  rw [u,map_smul,ex i N,here,Finsupp.smul_single,Finsupp.smul_single,smul_comm]

theorem reflected_raw (cov : Covariant X.R0) (u : Raw) (d : ℂ) (hd : d ≠ 0)
    (r : NameList.ρ n.φ = d • n.φb)
    (a : ∀ i N, X.R0.ren i N n.φ = (X.Z i N : ℂ) • here u) (i N : ℕ) :
    X.R0.ren i N n.φb = (X.Z i N : ℂ) • here (mate u d) := by
  have f : n.φb = d⁻¹ • lrefl (0 - 1) n.φ := by
    rw [← show NameList.ρ = lrefl (0 - 1) from rfl,r,inv_smul_smul₀ hd]
  change fam X.R0 n.φb i N = _
  rw [f,map_smul,cov.refl]
  ext1 γ
  change d⁻¹ • Symmetry.sign (0 - 1) γ • Symmetry.refl (0 - 1) (X.R0.ren i N n.φ γ) =
    (X.Z i N : ℂ) • here (mate u d) γ
  rw [a,Finsupp.smul_apply]
  by_cases h : γ = []
  · subst γ
    simp only [here,Finsupp.single_eq_same,Symmetry.sign,List.count_nil,pow_zero,one_smul,
      map_smulₛₗ,Complex.conj_ofReal,mate]
    rw [smul_comm]
  · simp [here,Finsupp.single_apply,h,Ne.symm h]

end ChiralAlignment

#print axioms ChiralAlignment.scaled_plus
#print axioms ChiralAlignment.reflected_raw
