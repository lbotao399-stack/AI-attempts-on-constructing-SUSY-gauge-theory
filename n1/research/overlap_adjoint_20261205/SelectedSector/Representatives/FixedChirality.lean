import SelectedSector.ReadPair
import SelectedSector.LowReplacement
import SelectedSector.BareFamily
import SelectedSector.BilinearPrice

/-! The scalar in the microscopic identity can be prescribed if and
only if it has the uniform subpower bound. This statement concerns
the fields at the regulator, before a choice of limiting theory. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open LatticeGap LatticeDag.Symmetry LatticeDag.OneMap

open MassLift LatticeGap.Xi
variable {tr : Trajectory} {R S : Renormalization tr} {Z : ℕ → ℕ → ℝ}

theorem LowReplacement.classical (h : LowReplacement R S) (i N : ℕ)
    (V : Label) (γ : List (Fin 4)) :
    classicalZero.mkQ (S.ren i N V γ) = classicalZero.mkQ (R.ren i N V γ) := by
  obtain ⟨P,_,hp,e⟩ := h.same i N V
  rw [← sub_eq_zero,← map_sub,← Finsupp.sub_apply,e]
  by_cases hγ : γ = []
  · subst γ; rwa [Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne (Ne.symm hγ),map_zero]

theorem LowReplacement.canonical (h : LowReplacement R S) (i N : ℕ) (V : Third) :
    S.ren i N V.val = Finsupp.single [] (readPair (leading R i N V)) := by
  rw [h.low i N _ V.property]
  change _ = Finsupp.single [] (readPair (labelOf _ (weight R i N V)))
  rw [readPair_class]

theorem LowReplacement.plus_iff (h : LowReplacement R S) (i N : ℕ) (V : Third)
    (z : ℂ) : S.ren i N V.val = Finsupp.single [] (z • plusRaw) ↔
      leading R i N V = z • plusName := by
  constructor
  · intro e
    apply view_injective
    change classicalZero.mkQ (R.ren i N V.val []) = _
    rw [← h.classical,e,Finsupp.single_eq_same,map_smul,map_smul]
    rfl
  · intro e
    rw [h.canonical,e,map_smul,show readPair plusName = plusRaw from
      (readPair_class plus_mem).trans alternate_plus]

structure ExactFields (R : Renormalization tr) (Z : ℕ → ℕ → ℝ) : Prop where
  symmetry : Covariant R
  readback : ∀ i N V, classicalZero.mkQ (R.ren i N V []) = (Z i N : ℂ) • V.val
  bilinear : ∀ i N (V : Third),
    R.ren i N V.val = Finsupp.single [] ((Z i N : ℂ) • readPair V)

theorem ExactFields.plus (h : ExactFields R Z) (i N : ℕ) :
    R.ren i N plusName.val = Finsupp.single [] ((Z i N : ℂ) • plusRaw) := by
  rw [h.bilinear,show readPair plusName = plusRaw from
    (readPair_class plus_mem).trans alternate_plus]

theorem ExactFields.injective (h : ExactFields R Z) {i N : ℕ} (hz : 0 < Z i N) :
    Function.Injective (R.ren i N) := by
  intro V W e
  have k := h.readback i N V
  rw [e,h.readback] at k
  exact Subtype.ext (smul_right_injective _ (Complex.ofReal_ne_zero.mpr hz.ne') k.symm)

theorem exactFields_iff : (∃ R : Renormalization tr, ExactFields R Z) ↔ Subpower tr Z := by
  constructor
  · rintro ⟨R,h⟩
    exact plus_price plusName.property h.plus
  · intro hZ
    obtain ⟨M,hM⟩ := lift_symmetric
    obtain ⟨S,hS,h⟩ := replace_low (hM.covariant hZ)
    refine ⟨S,hS,fun i N V => (h.classical i N V []).trans (hM.readback hZ i N V),?_⟩
    intro i N V
    have e : leading (hM.fields hZ) i N V = (Z i N : ℂ) • V :=
      Subtype.ext (Subtype.ext (hM.readback hZ i N V.val))
    rw [h.canonical,e,map_smul]

#print axioms XuGap.SelectedSector.LowReplacement.classical
#print axioms XuGap.SelectedSector.LowReplacement.canonical
#print axioms XuGap.SelectedSector.LowReplacement.plus_iff
#print axioms XuGap.SelectedSector.ExactFields
#print axioms XuGap.SelectedSector.ExactFields.plus
#print axioms XuGap.SelectedSector.ExactFields.injective
#print axioms XuGap.SelectedSector.exactFields_iff
end XuGap.SelectedSector
