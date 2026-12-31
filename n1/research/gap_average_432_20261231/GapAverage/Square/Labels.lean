import GapAverage.Square.Nodes
import GapAverage.Frames.Basic

open GoT GoT.Theory
open GapAverage.Frames

namespace GapAverage.Square

/-- The current curl and triviality of rotations pass between frames with the same zero fields. -/
theorem labelsNode : LabelsNode := by
  rintro V _ _ o j d δ δstar N T F K K' ⟨fr⟩ ⟨fr'⟩ same
  have hk : LinearMap.ker fr.q = LinearMap.ker fr'.q := by
    ext v
    rw [LinearMap.mem_ker, LinearMap.mem_ker, fr.kernel, fr'.kernel]
    exact (same v).symm
  let l := (fr.q.quotKerEquivOfSurjective fr.surjective).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ hk ≪≫ₗ fr'.q.quotKerEquivOfSurjective fr'.surjective
  have hl (v) : l (fr.q v) = fr'.q v := by
    simp only [l, LinearEquiv.trans_apply, LinearMap.quotKerEquivOfSurjective_symm_apply,
      Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
  have mem (n x) : l x ∈ K'.dim n ↔ x ∈ K.dim n := by
    rw [fr'.dim, fr.dim]
    constructor
    · rintro ⟨v, hv, eq⟩
      exact ⟨v, hv, l.injective ((hl v).trans eq)⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, hv, (hl v).symm⟩
  have rot (g x) : l (K.rot g x) = K'.rot g (l x) := by
    obtain ⟨v, rfl⟩ := fr.surjective x
    rw [fr.rot, hl, hl, fr'.rot]
  have varb (α x) : l (K.δb α x) = K'.δb α (l x) := by
    obtain ⟨v, rfl⟩ := fr.surjective x
    rw [fr.variation_star, map_neg, hl, hl, fr'.variation_star]
  constructor
  · rintro ⟨B, hB, ⟨left, weight⟩, fixed, curl⟩
    have der (μ x) : l (K.der μ x) = K'.der μ (l x) := by
      obtain ⟨v, rfl⟩ := fr.surjective x
      rw [fr.der, map_neg, hl, hl, fr'.der]
    have Jb (μ α) : l (K.Jb μ α) = K'.Jb μ α := by
      rw [fr.Jb, map_neg, map_smul, hl, fr'.Jb]
    refine ⟨l B, (mem _ _).2 hB, ⟨fun A => ?_, fun z D hD => ?_⟩, fun t D hD => ?_, ?_⟩
    · rw [← rot, left]
    · rw [← rot, weight z D hD, map_smul]
    · rw [← rot, fixed t D hD]
    · simpa only [dd, bi, LinearMap.sum_apply, LinearMap.smul_apply, map_sub, map_sum, map_smul, der, Jb, varb] using congrArg l curl
  · intro h n x' hx hδ A
    obtain ⟨x, rfl⟩ := l.surjective x'
    have hz : K.δb 0 x = 0 := l.injective (by rw [varb, hδ, map_zero])
    obtain ⟨w, hw, eq⟩ := h n x ((mem _ _).1 hx) hz A
    exact ⟨l w, (mem _ _).2 hw, by rw [← rot, ← map_sub, eq, varb]⟩

/-- The vacuum expectation of the bilinear has the same value in both frames. -/
theorem condensateNode : CondensateNode := by
  rintro V _ _ o j d δ δstar N F K K' hF hr ⟨fr⟩ ⟨fr'⟩ ⟨v, hv, one⟩
  refine ⟨v, hv, fun h => ?_⟩
  rw [← one h, fr'.φ, fr.φ, vacuum_e fr' hF hr, vacuum_e fr hF hr, field_e, field_e, inner_e, inner_e]

end GapAverage.Square
