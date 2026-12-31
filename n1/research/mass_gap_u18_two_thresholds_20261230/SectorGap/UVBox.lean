import LatticeDag.SectorNodes

/-!
# A finite test for fluctuations of sector moments

A normalized finite linear combination of translates preserves the
vacuum matrix element in every sector. In particular one may use a
spatial box without a large-time or continuum clustering assumption.
Only the norm of the combined vector is charged to the mixture.
-/

noncomputable section
open scoped ComplexConjugate InnerProductSpace Topology
open MeasureTheory Filter GoT LatticeGap LatticeDag.Sectors

namespace SectorGap.UV

variable {T : Theory} {D : Decomposition T}

/-- Finite translation rule. Real uniform weights are permitted. -/
structure Rule where
  count : ℕ
  x : Fin count → E4
  w : Fin count → ℂ
  total : ∑ j, w j = 1

def Rule.act (B : Rule) (X : Combo T) : Combo T :=
  ∑ j, B.w j • shift T (B.x j) X

theorem Rule.support (B : Rule) {X : Combo T} (hc : X ∈ cpt T) :
    B.act X ∈ cpt T :=
  (cpt T).sum_mem fun j _ => (cpt T).smul_mem _ (shift_mem (B.x j) hc)

/-- The empty word in the common label space. -/
def oneWord (T : Theory) : Combo T := Finsupp.single [] 1

theorem oneWord_mem (T : Theory) : oneWord T ∈ cpt T :=
  Finsupp.single_mem_supported ℂ _ (by simp)

theorem oneWord_vec (F : Sector T) : vec F (oneWord T) = F.Ω := by
  rw [oneWord, vec_single, one_smul]
  rfl

def reading (F : Sector T) (X : Combo T) : ℂ :=
  ⟪(F.Ω : F.H), (vec F X : F.H)⟫_ℂ

theorem Rule.preserve (B : Rule) {F : Sector T} (hF : Fields F.theory) (X : Combo T) :
    reading F (B.act X) = reading F X := by
  have vac (x : E4) : F.U.trans x F.Ω = F.Ω := hF.vacuum_trans x
  simp only [reading, Rule.act, map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul,
    inner_sum, inner_smul_right, vec_shift hF, Move.inner_trans, vac]
  rw [← Finset.sum_mul, B.total, one_mul]

def price (B : Rule) (X : Combo T) : ℝ :=
  ‖(vec (whole T) (B.act X) : T.H)‖ ^ 2

/-- No use of uniqueness or of a spectral gap in the fibres. -/
theorem estimate (hT : Fields T) (hD : Decomposes D) (B : Rule)
    {X : Combo T} (hc : X ∈ cpt T) :
    Integrable (fun a => ‖reading (D.F a) X‖ ^ 2) D.μ ∧
      (∫ a, ‖reading (D.F a) X‖ ^ 2 ∂D.μ) ≤ price B X := by
  have good := good_fields hD
  obtain ⟨i, eq⟩ := average_sq (D := D) hT hD.average good (B.support hc)
  have m : Integrable (fun a => reading (D.F a) X) D.μ := by
    have u := (average (D := D) hT hD.average good hc (oneWord_mem T)).1
    simpa only [reading, oneWord_vec] using u
  have b : ∀ᵐ a ∂D.μ, ‖reading (D.F a) X‖ ^ 2 ≤ ‖(vec (D.F a) (B.act X) : (D.F a).H)‖ ^ 2 := by
    filter_upwards [good] with a fa
    rw [← B.preserve fa X]
    have n : ‖((D.F a).Ω : (D.F a).H)‖ = 1 := fa.vacuum_norm
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_inner_le_norm _ _).trans
      (by rw [n, one_mul])) 2
  have j : Integrable (fun a => ‖reading (D.F a) X‖ ^ 2) D.μ := by
    refine i.mono' (m.aestronglyMeasurable.norm.pow 2) ?_
    filter_upwards [b] with a ha
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using ha
  exact ⟨j, (integral_mono_ae j i b).trans_eq eq⟩

end SectorGap.UV
#print axioms SectorGap.UV.Rule.preserve
#print axioms SectorGap.UV.estimate
