import CompactRestriction
import ActualSourceLinearity

/-! Compact-only physical receiver of the actual connected-log average (7).
The full-word locked algebra is applied to the bookkeeping restriction;
all reported coefficients are the unchanged actual ones on compact words.
There is no positivity or continuity claim about the artificial extension. -/
set_option autoImplicit false
noncomputable section
namespace Step17Prep.Jet
open Step18.Canonical Step17Prep.Product Step17Prep.Subset Step17Prep.Exponent Step17Prep.Log
open Step17Prep.TranslationAverage Step17Prep.JointDensity Filter MeasureTheory
open scoped SchwartzMap Topology BigOperators

theorem compactRestrict_avg (a : ℝ) (M : ℕ+) (C : Coeff Letter) :
    averagedScalar a M (compactRestrict C)=compactRestrict (averagedScalar a M C) := by
  funext w
  by_cases hw : compactWord w
  · rw [compactRestrict_at _ _ hw]
    unfold averagedScalar avg avgWith
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    exact compactRestrict_at _ _ ((compactWord_translate _ _).mpr hw)
  · rw [compactRestrict_zero _ _ hw]
    unfold averagedScalar avg avgWith
    have hz (r : Residues M) :
        compactRestrict C ((productTranslation a).act (representative M r) w)=0 :=
      compactRestrict_zero _ _ (fun h => hw ((compactWord_translate _ _).mp h))
    simp only [hz,Finset.sum_const_zero,mul_zero]

theorem compactRestrict_micro {a : ℝ} {F : Coeff Letter}
    (h : ProductMicroInvariant a F) : ProductMicroInvariant a (compactRestrict F) := by
  intro d w
  change compactRestrict F (w.map (translateLetter (meshVector a d)))=compactRestrict F w
  by_cases hw : compactWord w
  · rw [compactRestrict_at _ _ hw,compactRestrict_at _ _ ((compactWord_translate _ _).mpr hw)]
    exact h d w
  · rw [compactRestrict_zero _ _ hw,
      compactRestrict_zero _ _ (fun he => hw ((compactWord_translate _ _).mp he))]

theorem compactRestrict_unit {F : Coeff Letter} (h : UnitEven grade F) :
    UnitEven grade (compactRestrict F) :=
  ⟨by rw [compactRestrict_nil]; exact h.1,compactRestrict_even h.2⟩

/-- The actual old polynomial is restricted, not computed with a different
subtraction or partition of the physical source. -/
theorem restrict_oldSource (a : ℝ) (M : ℕ+) (C Zns : Coeff Letter) (c0 : C []=0)
    (ce : EvenCoeff grade C) :
    (averagedFiniteSource a M (compactRestrict C) (compactRestrict Zns)
      (by rw [compactRestrict_nil]; exact c0) (compactRestrict_even ce)).oldSource
    = compactRestrict (averagedFiniteSource a M C Zns c0 ce).oldSource := by
  change conv grade (actualExp grade (-compactRestrict C)) (compactRestrict Zns) =
    compactRestrict (conv grade (actualExp grade (-C)) Zns)
  rw [← compactRestrict_neg,compactRestrict_exp,compactRestrict_conv]

theorem restrict_delta (a : ℝ) (M : ℕ+) (C Zns : Coeff Letter) (c0 : C []=0)
    (ce : EvenCoeff grade C) :
    (averagedFiniteSource a M (compactRestrict C) (compactRestrict Zns)
      (by rw [compactRestrict_nil]; exact c0) (compactRestrict_even ce)).delta
    = compactRestrict (averagedFiniteSource a M C Zns c0 ce).delta := by
  change compactRestrict C-averagedScalar a M (compactRestrict C) =
    compactRestrict (C-averagedScalar a M C)
  rw [compactRestrict_avg,compactRestrict_sub]

theorem restrict_newSource (a : ℝ) (M : ℕ+) (C Zns : Coeff Letter) (c0 : C []=0)
    (ce : EvenCoeff grade C) :
    (averagedFiniteSource a M (compactRestrict C) (compactRestrict Zns)
      (by rw [compactRestrict_nil]; exact c0) (compactRestrict_even ce)).newSource
    = compactRestrict (averagedFiniteSource a M C Zns c0 ce).newSource := by
  change conv grade (actualExp grade (-averagedScalar a M (compactRestrict C))) (compactRestrict Zns) =
    compactRestrict (conv grade (actualExp grade (-averagedScalar a M C)) Zns)
  rw [compactRestrict_avg,← compactRestrict_neg,compactRestrict_exp,compactRestrict_conv]

theorem restrict_connectedCellDelta (a0 : ℝ) (Z : Coeff Letter) :
    connectedCellDelta a0 (compactRestrict Z)=compactRestrict (connectedCellDelta a0 Z) := by
  funext w
  unfold connectedCellDelta
  rw [compactRestrict_log]
  simp_rw [compactRestrict_translated]
  by_cases hw : compactWord w
  · simp only [compactRestrict_at _ _ hw]
  · simp only [compactRestrict_zero _ _ hw,cellAverage,integral_zero,mul_zero,sub_zero]

theorem restrict_connectedCorrected (a0 : ℝ) (Z : Coeff Letter) :
    connectedCorrected a0 (compactRestrict Z)=compactRestrict (connectedCorrected a0 Z) := by
  unfold connectedCorrected
  rw [restrict_connectedCellDelta,compactRestrict_exp,compactRestrict_conv]

/-- Actual fixed-period cutoff and then outer volume on the compact profile
carrier, with the same lattice spacing, residue cell and finite data. In
contrast to the old record, no full-Schwartz equicontinuity or coefficient
norm premise is needed, only source jets on coherent compact support sets. -/
structure CompactAveragedZTwoStage (a0 : ℝ) (Z : Coeff Letter) where
  a : ℕ → ℕ → ℝ
  M : ℕ → ℕ → ℕ+
  C : ℕ → ℕ → Coeff Letter
  Zns : ℕ → ℕ → Coeff Letter
  c0 : ∀ p n,C p n []=0
  ce : ∀ p n,EvenCoeff grade (C p n)
  hns : ∀ p n,UnitEven grade (Zns p n)
  hnsi : ∀ p n,ProductMicroInvariant (a p n) (Zns p n)
  perZ : ℕ → Coeff Letter
  zcut : ∀ p,CompactShiftedZLimit a0
    (fun n => (averagedFiniteSource (a p n) (M p n) (C p n) (Zns p n) (c0 p n) (ce p n)).oldSource) (perZ p)
  mesh : ∀ p,∀ᶠ n in atTop,0<a p n ∧ a p n*((M p n).val:ℝ)=a0
  mesh_zero : ∀ p,Tendsto (a p) atTop (𝓝 0)
  zvol : CompactShiftedZLimit a0 perZ Z

namespace CompactAveragedZTwoStage
variable {a0 : ℝ} {Z : Coeff Letter} (s : CompactAveragedZTwoStage a0 Z)

def finite (p n : ℕ) : FiniteScalarSource grade :=
  averagedFiniteSource (s.a p n) (s.M p n) (s.C p n) (s.Zns p n) (s.c0 p n) (s.ce p n)

/-- Bookkeeping input of the existing all-word log receiver, not a new physical
full-Schwartz source. Actual cutoffs/periods/limits are unchanged on the
compact carrier. -/
def restricted : AveragedZTwoStage a0 (compactRestrict Z) where
  a := s.a
  M := s.M
  C := fun p n => compactRestrict (s.C p n)
  Zns := fun p n => compactRestrict (s.Zns p n)
  c0 := fun p n => by rw [compactRestrict_nil]; exact s.c0 p n
  ce := fun p n => compactRestrict_even (s.ce p n)
  hns := fun p n => compactRestrict_unit (s.hns p n)
  hnsi := fun p n => compactRestrict_micro (s.hnsi p n)
  perZ := fun p => compactRestrict (s.perZ p)
  zcut := fun p => by
    have he : (fun n =>
      (averagedFiniteSource (s.a p n) (s.M p n) (compactRestrict (s.C p n)) (compactRestrict (s.Zns p n))
        (by rw [compactRestrict_nil]; exact s.c0 p n) (compactRestrict_even (s.ce p n))).oldSource) =
      (fun n => compactRestrict (s.finite p n).oldSource) :=
      funext (fun n => restrict_oldSource _ _ _ _ _ _)
    change ShiftedZLimit a0 _ (compactRestrict (s.perZ p))
    rw [he]
    exact (s.zcut p).restricted
  mesh := s.mesh
  mesh_zero := s.mesh_zero
  zvol := s.zvol.restricted

theorem restricted_finite_delta (p n : ℕ) :
    (s.restricted.finite p n).delta = compactRestrict (s.finite p n).delta :=
  restrict_delta _ _ _ _ _ _

theorem restricted_finite_new (p n : ℕ) :
    (s.restricted.finite p n).newSource = compactRestrict (s.finite p n).newSource :=
  restrict_newSource _ _ _ _ _ _

/-- Actual cutoff limit (7) on compact words, with the exact 4D cell quadrature
and connected logarithm. No convergence of C or PC separately. -/
theorem dcut (ha0 : 0<a0) (p : ℕ) (w : List Letter) (hw : compactWord w) :
    Tendsto (fun n => (s.finite p n).delta w) atTop (𝓝 (connectedCellDelta a0 (s.perZ p) w)) := by
  have h := s.restricted.dcut ha0 p w
  simp only [restricted_finite_delta,compactRestrict_at _ _ hw] at h
  change Tendsto _ _ (𝓝 (connectedCellDelta a0 (compactRestrict (s.perZ p)) w)) at h
  rwa [restrict_connectedCellDelta,compactRestrict_at _ _ hw] at h

theorem dvol (ha0 : 0<a0) (w : List Letter) (hw : compactWord w) :
    Tendsto (fun p => connectedCellDelta a0 (s.perZ p) w) atTop (𝓝 (connectedCellDelta a0 Z w)) := by
  have h := s.restricted.dvol ha0 w
  change Tendsto (fun p => connectedCellDelta a0 (compactRestrict (s.perZ p)) w) _ _ at h
  simpa only [restrict_connectedCellDelta,compactRestrict_at _ _ hw] using h

/-- Actual corrected coefficient cutoff limit. -/
theorem bcut (ha0 : 0<a0) (p : ℕ) (w : List Letter) (hw : compactWord w) :
    Tendsto (fun n => (s.finite p n).newSource w) atTop (𝓝 (connectedCorrected a0 (s.perZ p) w)) := by
  have h := (s.restricted.scalarLimits ha0).bcut p w
  change Tendsto (fun n => (s.restricted.finite p n).newSource w) _
    (𝓝 (connectedCorrected a0 (compactRestrict (s.perZ p)) w)) at h
  simpa only [restricted_finite_new,restrict_connectedCorrected,compactRestrict_at _ _ hw] using h

theorem bvol (ha0 : 0<a0) (w : List Letter) (hw : compactWord w) :
    Tendsto (fun p => connectedCorrected a0 (s.perZ p) w) atTop (𝓝 (connectedCorrected a0 Z w)) := by
  have h := (s.restricted.scalarLimits ha0).bvol w
  change Tendsto (fun p => connectedCorrected a0 (compactRestrict (s.perZ p)) w) _ _ at h
  simpa only [restrict_connectedCorrected,compactRestrict_at _ _ hw] using h

end CompactAveragedZTwoStage

#print axioms compactRestrict_avg
#print axioms compactRestrict_micro
#print axioms restrict_oldSource
#print axioms restrict_delta
#print axioms restrict_newSource
#print axioms restrict_connectedCellDelta
#print axioms restrict_connectedCorrected
#print axioms CompactAveragedZTwoStage.dcut
#print axioms CompactAveragedZTwoStage.dvol
#print axioms CompactAveragedZTwoStage.bcut
#print axioms CompactAveragedZTwoStage.bvol
end Step17Prep.Jet
