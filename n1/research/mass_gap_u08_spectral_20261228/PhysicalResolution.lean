import XuGap.DiagonalFibre

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Full squared-height resolution for the original half-overlap

Only the nonzero gauge-density region enters the statements. At
any cutoff each level is the full eigenspace, including the origin.
-/

open XuGap.ActualU1PolaritySpectralU01
open scoped ComplexOrder
variable {n : ℕ} [NeZero n] {U : Config n} {β : ℝ}

open Classical in
def atom (U : Config n) (s : ℝ) : Op n :=
  if h : ∃ P, IsFibre (singularGram U) s P then h.choose else 0

theorem atom_fibre (ha : gaugeDensity β U ≠ 0) (s : ℝ) :
    IsFibre (singularGram U) s (atom U s) := by
  have h : ∃ P, IsFibre (singularGram U) s P := by
    apply projection_exists
    rw [star_sub,singular_star ha,star_smul,star_one,Complex.star_def,Complex.conj_ofReal]
  rw [atom,dif_pos h]
  exact h.choose_spec

theorem atom_adjoint (ha : gaugeDensity β U ≠ 0) (s : ℝ) :
    star (atom U s) = atom U s :=
  (atom_fibre ha s).adjoint (singular_star ha)

theorem atom_chir (ha : gaugeDensity β U ≠ 0) (s : ℝ) :
    atom U s * chir = chir * atom U s :=
  (atom_fibre ha s).commutes _ (singular_chir ha)

theorem atom_charge (ha : gaugeDensity β U ≠ 0) (s : ℝ) :
    (atom U s)ᵀ * charge = charge * atom U s :=
  (atom_fibre ha s).transfers _ (singular_charge ha)

theorem atom_overlap (ha : gaugeDensity β U ≠ 0) (s : ℝ) :
    atom U s * overlap U = overlap U * atom U s :=
  (atom_fibre ha s).commutes _ (singular_comm ha)

theorem atom_star_overlap (ha : gaugeDensity β U ≠ 0) (s : ℝ) :
    atom U s * star (overlap U) = star (overlap U) * atom U s := by
  simpa only [star_mul,atom_adjoint ha] using congrArg star (atom_overlap ha s).symm

def Resolves (U : Config n) (S : Finset ℝ) : Prop :=
  (∀ s ∈ S, 0 ≤ s) ∧ ∑ s ∈ S, atom U s = 1

theorem original_resolution (ha : gaugeDensity β U ≠ 0) : ∃ S, Resolves U S := by
  have h : (hermD U).IsHermitian := (actual_axial U β ha).herm
  let V := h.eigenvectorUnitary
  let d := h.eigenvalues
  let e := d*d
  have g : singularGram U = spec V.val e := by
    have t : hermD U = spec V.val d := h.spectral_theorem
    rw [singularGram,t,spec_mul _ V.property.1]
  refine ⟨univ.image e,?_,?_⟩
  · intro s hs
    obtain ⟨i,_,rfl⟩ := mem_image.mp hs
    exact mul_self_nonneg _
  · refine Eq.trans ?_ (levels_resolve V.property.2 e)
    apply sum_congr rfl
    intro s _
    apply (atom_fibre ha s).unique
    rw [g]
    exact level_fibre V.property.1 V.property.2 e s

theorem outside_resolution (ha : gaugeDensity β U ≠ 0)
    {S : Finset ℝ} (p : Resolves U S) {s : ℝ} (hs : s ∉ S) : atom U s = 0 := by
  calc
    atom U s = atom U s * (∑ t ∈ S, atom U t) := by rw [p.2,mul_one]
    _ = 0 := by
      rw [mul_sum]
      exact sum_eq_zero fun t ht => (atom_fibre ha s).disjoint (atom_fibre ha t)
        (fun e => hs (e.symm ▸ ht))

#print axioms XuGap.OriginalMeasure.Occupied.atom_fibre
#print axioms XuGap.OriginalMeasure.Occupied.atom_adjoint
#print axioms XuGap.OriginalMeasure.Occupied.atom_chir
#print axioms XuGap.OriginalMeasure.Occupied.atom_charge
#print axioms XuGap.OriginalMeasure.Occupied.atom_overlap
#print axioms XuGap.OriginalMeasure.Occupied.atom_star_overlap
#print axioms XuGap.OriginalMeasure.Occupied.original_resolution
#print axioms XuGap.OriginalMeasure.Occupied.outside_resolution

end XuGap.OriginalMeasure.Occupied
