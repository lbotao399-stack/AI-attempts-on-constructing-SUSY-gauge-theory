import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.Adjoint

open Set
namespace DotD12Multiplier

variable {W K H : Type*}
  [AddCommGroup W] [Module ℂ W]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Sectors Theorem 2(b), inequality (10): the square-root Gram reads
of the two word evaluations and commutation give the norm bound.
No isometry assumption on the central multiplier is needed. -/
theorem word_norm_bound (eval shifted : W →ₗ[ℂ] H)
    (ω : K) (z : K →L[ℂ] K) (c : W → K →L[ℂ] K)
    (hbase : ∀ a, ‖eval a‖ = ‖c a ω‖)
    (hshift : ∀ a, ‖shifted a‖ = ‖c a (z ω)‖)
    (hcomm : ∀ a, c a (z ω) = z (c a ω)) :
    ∀ a, ‖shifted a‖ ≤ ‖z‖ * ‖eval a‖ := by
  intro a
  rw [hshift, hcomm, hbase]
  exact z.le_opNorm (c a ω)

/-- All genuine linear relations among the original cyclic words
survive shifting by the central operator. -/
theorem word_relations (eval shifted : W →ₗ[ℂ] H) (C : ℝ)
    (h : ∀ a, ‖shifted a‖ ≤ C * ‖eval a‖) :
    LinearMap.ker eval ≤ LinearMap.ker shifted := by
  intro a ha
  have ha' : eval a = 0 := LinearMap.mem_ker.1 ha
  have hn := h a
  rw [ha', norm_zero, mul_zero] at hn
  exact LinearMap.mem_ker.2 (norm_eq_zero.1 (le_antisymm hn (norm_nonneg _)))

/-- Extend the word rule on its actual dense range, rather than choosing
representatives of formal words. The extension is unique and bounded. -/
theorem bounded_extension (eval shifted : W →ₗ[ℂ] H) (C : ℝ)
    (hC : 0 ≤ C) (hd : DenseRange eval)
    (h : ∀ a, ‖shifted a‖ ≤ C * ‖eval a‖) :
    ∃! Z : H →L[ℂ] H, (∀ a, Z (eval a) = shifted a) ∧ ‖Z‖ ≤ C := by
  let Z := shifted.extendOfNorm eval
  refine ⟨Z, ⟨fun a => LinearMap.extendOfNorm_eq hd ⟨C,h⟩ a,
    LinearMap.opNorm_extendOfNorm_le hd hC h⟩, ?_⟩
  intro V hV
  apply Eq.symm
  exact LinearMap.extendOfNorm_unique hd C h V (LinearMap.ext hV.1)

/-- Once the actual extension restricts to z on the isometric ground
inclusion, the bound is sharp, as in Sectors Theorem 2(b). -/
theorem extension_norm_exact (i : K →ₗᵢ[ℂ] H) (z : K →L[ℂ] K)
    (Z : H →L[ℂ] H) (hZ : ‖Z‖ ≤ ‖z‖)
    (hrestr : ∀ v, Z (i v) = i (z v)) :
    ‖Z‖ = ‖z‖ := by
  apply le_antisymm hZ
  apply z.opNorm_le_bound (norm_nonneg Z)
  intro v
  calc
    ‖z v‖ = ‖i (z v)‖ := (i.norm_map (z v)).symm
    _ = ‖Z (i v)‖ := by rw [hrestr]
    _ ≤ ‖Z‖ * ‖i v‖ := Z.le_opNorm (i v)
    _ = ‖Z‖ * ‖v‖ := by rw [i.norm_map]

end DotD12Multiplier
#print axioms DotD12Multiplier.word_norm_bound
#print axioms DotD12Multiplier.word_relations
#print axioms DotD12Multiplier.bounded_extension
#print axioms DotD12Multiplier.extension_norm_exact

open scoped InnerProductSpace
namespace DotD12Multiplier
variable {W K H : Type*}
  [AddCommGroup W] [Module ℂ W]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem norm_of_gram {v : H} {w : K}
    (h : ⟪v,v⟫_ℂ = ⟪w,w⟫_ℂ) : ‖v‖ = ‖w‖ := by
  have heq := congrArg (RCLike.re (K := ℂ)) h
  rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at heq
  nlinarith [norm_nonneg v, norm_nonneg w]

/-- Sectors (10) through (2) as one actual bounded-extension statement:
the original and shifted word Gram readings, the square-root commutation
and cyclic density suffice for a unique bounded original-space operator. -/
theorem original_bounded_multiplier (eval shifted : W →ₗ[ℂ] H)
    (ω : K) (z : K →L[ℂ] K) (c : W → K →L[ℂ] K)
    (hd : DenseRange eval)
    (hbase : ∀ a, ⟪eval a,eval a⟫_ℂ = ⟪c a ω,c a ω⟫_ℂ)
    (hshift : ∀ a, ⟪shifted a,shifted a⟫_ℂ = ⟪c a (z ω),c a (z ω)⟫_ℂ)
    (hcomm : ∀ a, c a (z ω) = z (c a ω)) :
    ∃! Z : H →L[ℂ] H, (∀ a, Z (eval a) = shifted a) ∧ ‖Z‖ ≤ ‖z‖ := by
  exact bounded_extension eval shifted ‖z‖ (norm_nonneg z) hd
    (word_norm_bound eval shifted ω z c (fun a => norm_of_gram (hbase a))
      (fun a => norm_of_gram (hshift a)) hcomm)

end DotD12Multiplier
#print axioms DotD12Multiplier.original_bounded_multiplier
