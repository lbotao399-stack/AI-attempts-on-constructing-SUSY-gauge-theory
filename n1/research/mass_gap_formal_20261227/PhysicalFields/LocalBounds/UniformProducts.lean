import XuGap.CompactProduct

/-!
# Uniform control of the same separated products before and after the limit

Apply the polynomial theorem a second time with the smoothing index
inside the parameter set. Inner identification then gives the norm
bound on the actual sequence at every stage, not just on the limit.
-/
noncomputable section
open MeasureTheory Filter Topology
namespace XuGap
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4500

variable {D H W ι : Type*} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {E : W → EnergyPieces D H} {m : ℕ} {C : ℝ} {b : ContDiffBump (0:ℝ)}
local notation "OpH" => H →L[ℂ] H

theorem Compose.uniform_products (S : ∀ w, SeparatedFields ι (E w) m C b)
    (hc : 0 ≤ C) (l : List ι) (hl : l.Nodup) (c : ι → ContDiffBump (0:ℝ))
    (R : ∀ w, ℕ → SeparatedFields ι (E w) m C b)
    (h : ∀ w j i, TimeAverageOf ((R w j).field i) ((S w).field i)
      (timeDilate (timeBump (c i)) (2^j))) :
    ∃ (r : ℕ) (M : ℝ), 0 ≤ M ∧ ∀ w (L : ℝ), 0 ≤ L →
      ∀ a : EnergyInput (E w) (⌊L⌋₊+1), ∀ P : OpH, ‖P‖ ≤ 1 → ∀ X : ℕ → OpH,
      (∀ j v, X j v = P ((E w).read (⌊L⌋₊+1)
        ((S w).smoothWord (fun i => timeDilate (timeBump (c i)) (2^j)) l (a.includeBand v)))) →
      (∃ U : OpH, (S w).AtTimeZero l a U ∧ Tendsto X atTop (𝓝 (P * U))) ∧
      (∀ j, ‖X j‖ ≤ M*(1+L)^r) := by
  obtain ⟨_,_,_,ha⟩ := SeparatedFields.compact_polynomial S hc l hl c R h
  obtain ⟨r,M,hm,hb⟩ := SeparatedFields.polynomial (P := W × ℕ)
    (F := fun ij => E ij.1) (fun ij => R ij.1 ij.2) hc l hl
  refine ⟨r,M,hm,?_⟩
  intro w L hL a P hp X hX
  constructor
  · obtain ⟨U,V,t,hV,hlim,_⟩ := ha w L hL a
    refine ⟨U,t,(tendsto_const_nhds.mul hlim).congr' (Eventually.of_forall fun j => ?_)⟩
    ext v
    rw [ContinuousLinearMap.mul_apply,hV,hX]
  · intro j
    obtain ⟨Y,eq,hy⟩ := hb (w,j) L hL a
    have same : X j = P * Y := by
      ext v
      rw [ContinuousLinearMap.mul_apply,hX,
        (S w).inner_identify (R w j) _ (h w j) l a Y eq v]
    rw [same]
    exact hy P hp

#print axioms XuGap.Compose.uniform_products
end XuGap
