import ExactContacts.NormalLift

/-!
# A positive form on the full classical label space

Use the minimal grouped representative on each exact weight.
Positivity holds on any filtration level, including combinations
of different degrees. This gives invariant complements without
ordering a basis of colour or spin components.
-/

noncomputable section
open LatticeGap LatticeDag.Symmetry LatticeDag.OneMap
open SectorGap.LocalOrder SectorGap.LocalOrder.Jets
namespace ExactContacts

theorem roster_definite {k : ℕ} {P : Raw} (h : P ∈ rawDim k) (e : pairing P P = 0) :
    P = 0 := by
  have t : (∑ u ∈ Wick.roster k, Complex.normSq (coeffL u P)) = 0 := by
    apply Complex.ofReal_injective
    have a := congrArg (pairing P) (Wick.expand_raw h)
    rw [e] at a
    rw [Complex.ofReal_sum,Complex.ofReal_zero,a]
    simp only [map_sum,map_smul,smul_eq_mul,pair_word,← Complex.mul_conj]
    rfl
  have b := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg _)).mp t
  rw [Wick.expand_raw h]
  exact Finset.sum_eq_zero fun i hi => by rw [Complex.normSq_eq_zero.mp (b i hi),zero_smul]

def labelForm : Label →ₛₗ[starRingEnd ℂ] Module.Dual ℂ Label where
  toFun V := (pairing (sectionMap V)).comp sectionMap
  map_add' V W := by ext U; simp
  map_smul' c V := by ext U; simp

theorem label_definite {V : Label} (e : labelForm V V = 0) : V = 0 := by
  obtain ⟨k,t⟩ := exists_dim V
  have h := roster_definite (section_fields t).1.1 e
  apply Subtype.ext
  rw [← section_rep,h,map_zero]
  rfl

variable {σ : ℂ →+* ℂ} {T : Label →ₛₗ[σ] Label} {A : Raw →ₛₗ[σ] Raw}

theorem label_metric (a : Stable A) (t : ∀ V, sectionMap (T V) = A (sectionMap V))
    (V W : Label) : labelForm (T V) (T W) = σ (labelForm V W) := by
  change pairing (sectionMap (T V)) (sectionMap (T W)) = _
  rw [t,t,a.metric]
  rfl

end ExactContacts
