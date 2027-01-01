import ChiralAlignment.Raw
import LatticeDag.Split.Descend

/-! Bare matching at all cutoffs. The zero-mass auxiliary is used on both routes. On the massless route the very same formula holds on A. -/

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

def Bare (R : Renormalization P.tr) (X : LatticeGap.Xi.Auxiliary P)
    (n : Names) (c d : ℂ) : Prop :=
  ∀ i N, R.ren i N n.φ = (X.Z i N : ℂ) • here (c • plusRaw) ∧
    R.ren i N n.φb = (X.Z i N : ℂ) • here (mate (c • plusRaw) d)

theorem sources (r : OneMap.Renorm X D) (li : Construct.ListConditions n) :
    ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧ NameList.ρ n.φ = d • n.φb ∧
      Bare X.R0 X n c d ∧ (P.tr.Massless → Bare P.R X n c d) := by
  obtain ⟨c,hc,h⟩ := scaled_plus li.name r.plus
  obtain ⟨d,hd,w⟩ := li.mirror.φ
  have b : Bare X.R0 X n c d :=
    fun i N => ⟨h i N,reflected_raw r.periodic _ d hd w h i N⟩
  exact ⟨c,d,hc,hd,w,b,fun m => X.R0_massless m ▸ b⟩

theorem derivatives {R : Renormalization P.tr} {c d : ℂ}
    (b : Bare R X n c d) (i N : ℕ) (γ : List (Fin 4)) (p : γ ≠ []) :
    R.ren i N n.φ γ = 0 ∧ R.ren i N n.φb γ = 0 := by
  rw [(b i N).1,(b i N).2]
  simp [Finsupp.smul_apply,here,Finsupp.single_apply,p,Ne.symm p]

theorem normalize {R : Renormalization P.tr} {c d : ℂ} (b : Bare R X n c d) (i N : ℕ) :
    (X.Z i N : ℂ)⁻¹ • R.ren i N n.φ = here (c • plusRaw) ∧
    (X.Z i N : ℂ)⁻¹ • R.ren i N n.φb = here (mate (c • plusRaw) d) := by
  have p : (X.Z i N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (X.Z_pos i N).ne'
  rw [(b i N).1,(b i N).2,inv_smul_smul₀ p,inv_smul_smul₀ p]
  exact ⟨rfl,rfl⟩

end ChiralAlignment

#print axioms ChiralAlignment.sources
#print axioms ChiralAlignment.derivatives
#print axioms ChiralAlignment.normalize
