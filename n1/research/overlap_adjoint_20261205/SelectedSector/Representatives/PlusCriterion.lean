import SelectedSector.PreservedP
import SelectedSector.FixedChirality
import LatticeDag.Renorm

/-! Exact polynomial matching on both tori. A single scalar phase
in the label is allowed by the proposed programme. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open LatticeGap LatticeDag.Symmetry LatticeDag.OneMap
open LatticeDag LatticeGap.Xi GoT
open ActualFiniteSU2OverlapU01
variable {P : Programme} (X : Auxiliary P) {S : Renormalization P.tr}

open MassLift

theorem plusClause_price (h : PlusClause X) : Subpower P.tr X.Z := by
  obtain ⟨c,_,V,hV,hX⟩ := h
  have e : V = c • plusName.val := Subtype.ext hV
  exact plus_price (R := X.R0) (V := V)
    (by rw [e]; exact Submodule.smul_mem _ _ plusName.property) hX

theorem plusClause_iff (ht : ¬ P.tr.Massless) (h : LowReplacement X.R0 S) :
    PlusClause (changeZero X ht S) ↔
      ∃ c : ℂ, c ≠ 0 ∧ ∀ i N, leading X.R0 i N (c • plusName) = (X.Z i N : ℂ) • plusName := by
  constructor
  · rintro ⟨c,hc,V,hV,hX⟩
    have e : V = (c • plusName).val := Subtype.ext hV
    subst V
    exact ⟨c,hc,fun i N => (h.plus_iff i N _ _).mp (hX i N)⟩
  · rintro ⟨c,hc,e⟩
    exact ⟨c,hc,(c • plusName).val,rfl,fun i N => (h.plus_iff i N _ _).mpr (e i N)⟩

theorem exact_prescription (ht : ¬ P.tr.Massless) (hc : Covariant X.R0)
    {c : ℂ} (hc₀ : c ≠ 0)
    (e : ∀ i N, leading X.R0 i N (c • plusName) = (X.Z i N : ℂ) • plusName) :
    ∃ Y : Auxiliary P, Y.Z = X.Z ∧ Y.lattice = X.lattice ∧ Y.d = X.d ∧
      Y.f = X.f ∧ Y.g = X.g ∧ Covariant Y.R0 ∧ PlusClause Y ∧
      LatticeDag.Xi.PlusExact Y (c • plusName).val ∧
      (∀ i N w, LatticeDag.Xi.corr0 Y i N w = LatticeDag.Xi.corr0 X i N w) ∧
      (∀ i N w, Y.corr i N w = X.corr i N w) ∧
      ∀ i N f g, X.pair i N f g =
        X.corr i N [((c • plusName).val,f),((c • plusName).val,g)] := by
  obtain ⟨T,hT,h⟩ := replace_low hc
  have ex : LatticeDag.Xi.PlusExact (changeZero X ht T) (c • plusName).val :=
    fun i N => (h.plus_iff i N _ _).mpr (e i N)
  refine ⟨changeZero X ht T,rfl,rfl,rfl,rfl,rfl,hT,
    (plusClause_iff X ht h).mpr ⟨c,hc₀,e⟩,ex,changeZero_AP X ht h,
    changeZero_P X ht h,fun i N f g => ?_⟩
  exact (LatticeDag.Xi.pair_of_exact ex i N f g).trans (changeZero_P X ht h i N _)

#print axioms XuGap.SelectedSector.plusClause_price
#print axioms XuGap.SelectedSector.plusClause_iff
#print axioms XuGap.SelectedSector.exact_prescription
end XuGap.SelectedSector
