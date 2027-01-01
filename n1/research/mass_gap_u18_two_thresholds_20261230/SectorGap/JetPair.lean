import SectorGap.JetLabels

/-!
# A Hermitian form on the free polynomial algebra

Declare the raw words orthonormal, before imposing classical
relations or gauge invariance. Finite dimensionality is required
only on a single slice, including the empty word in degree zero.
-/

noncomputable section
open LatticeGap LatticeDag.Symmetry
open SectorGap.LocalOrder.Wick (roster in_roster)
namespace SectorGap.LocalOrder.Jets

def wordForm (P : Raw) : Raw →ₗ[ℂ] ℂ := Wick.onLists (fun l => star (coeffL l P))

theorem wordForm_word (P : Raw) (l : List Factor) : wordForm P (word l) = star (coeffL l P) :=
  Wick.on_letters _ _

theorem on_words {f g : Raw →ₗ[ℂ] ℂ} (h : ∀ l, f (word l) = g (word l)) : f = g := by
  ext P
  induction mem_word P using Submodule.span_induction with
  | mem Q e => obtain ⟨l,rfl⟩ := e; exact h l
  | zero => rw [map_zero,map_zero]
  | add A B _ _ ha hb => rw [map_add,map_add,ha,hb]
  | smul c A _ ha => rw [map_smul,map_smul,ha]

def pairing : Raw →ₛₗ[starRingEnd ℂ] (Raw →ₗ[ℂ] ℂ) where
  toFun := wordForm
  map_add' P Q := by
    apply on_words
    intro l
    rw [LinearMap.add_apply,wordForm_word,wordForm_word,wordForm_word,map_add,star_add]
  map_smul' c P := by
    apply on_words
    intro l
    rw [LinearMap.smul_apply,wordForm_word,wordForm_word,map_smul,smul_eq_mul,star_mul',smul_eq_mul]
    rfl

theorem pair_word (P : Raw) (l : List Factor) :
    pairing P (word l) = star (coeffL l P) := wordForm_word _ _

theorem pair_words (l u : List Factor) :
    pairing (word l) (word u) = if l = u then 1 else 0 := by
  have q : coeffL u (word l) = if l = u then 1 else 0 := coeff_word _ _
  rw [pair_word,q]
  split <;> simp

theorem slice_sum {k : ℕ} {P : Raw} (h : P ∈ slice k) :
    P = ∑ u ∈ roster k, coeffL u P • word u := by
  unfold slice at h
  induction h using Submodule.span_induction with
  | mem Q e =>
    obtain ⟨l,d,_,rfl⟩ := e
    have q (u : List Factor) : coeffL u (word l) = if l = u then 1 else 0 :=
      coeff_word u l
    simp only [q,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq,if_pos ((in_roster k l).mpr d.le)]
  | zero => simp
  | add A B _ _ ha hb =>
    simp only [map_add,add_smul,Finset.sum_add_distrib,← ha,← hb]
  | smul c A _ ha =>
    simp only [map_smul,smul_assoc,← Finset.smul_sum,← ha]

theorem definite {k : ℕ} {P : Raw} (h : P ∈ slice k) (e : pairing P P = 0) : P = 0 := by
  have a : (∑ u ∈ roster k, Complex.normSq (coeffL u P)) = 0 := by
    apply Complex.ofReal_injective
    have d := congrArg (pairing P) (slice_sum h)
    rw [e] at d
    rw [Complex.ofReal_sum,Complex.ofReal_zero,d]
    simp only [map_sum,map_smul,smul_eq_mul,pair_word,← Complex.mul_conj]
    rfl
  have b := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg _)).mp a
  rw [slice_sum h]
  exact Finset.sum_eq_zero fun i hi => by rw [Complex.normSq_eq_zero.mp (b i hi),zero_smul]

theorem slice_finite (k : ℕ) : FiniteDimensional ℂ (slice k) := by
  apply Module.Finite.span_of_finite
  refine ((Wick.finite_lists k).image word).subset ?_
  rintro _ ⟨l,e,_,rfl⟩
  exact ⟨l,e.le,rfl⟩

end SectorGap.LocalOrder.Jets

#print axioms SectorGap.LocalOrder.Jets.pair_words
#print axioms SectorGap.LocalOrder.Jets.definite
#print axioms SectorGap.LocalOrder.Jets.slice_finite
