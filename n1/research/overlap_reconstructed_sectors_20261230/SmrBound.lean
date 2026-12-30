import TwnClaim
import PsgEnd

/-!
# Absolute first moment of a fibre pairing controlled by the two mixture norms
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open scoped NNReal ENNReal
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors
open TopologicalSpace
namespace ReconstructedSectors
variable {T : Theory}

theorem pkt_sub (F : Sector T) (X Y : Combo T) :
    pkt F (X-Y) = pkt F X - pkt F Y := by
  simp [pkt,map_sub]

theorem young_pair {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y : H) {t : ℝ} (ht : 0 < t) :
    ‖⟪x,y⟫_ℂ‖ ≤ (t*‖x‖^2+t⁻¹*‖y‖^2)/2 := by
  refine (norm_inner_le_norm x y).trans ?_
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add,← mul_assoc t t⁻¹,mul_inv_cancel₀ ht.ne']
  nlinarith [sq_nonneg (t*‖x‖-‖y‖)]

theorem first_moment {D : Decomposition T} (h : Fields T) (a : Averages D)
    (f : ∀ᵐ x ∂D.μ, Fields (D.F x).theory) {X Y : Combo T} (x : X ∈ cpt T) (y : Y ∈ cpt T) :
    (∫ u, ‖⟪pkt (D.F u) X,pkt (D.F u) Y⟫_ℂ‖ ∂D.μ) ≤
      ‖pkt (whole T) X‖ * ‖pkt (whole T) Y‖ := by
  have i := (average h a f y x).1.norm
  obtain ⟨ix,ex⟩ := average_sq h a f x
  obtain ⟨iy,ey⟩ := average_sq h a f y
  suffices (∫ u, ‖⟪pkt (D.F u) X,pkt (D.F u) Y⟫_ℂ‖ ∂D.μ) ≤
      1 * (√(‖pkt (whole T) X‖^2) * √(‖pkt (whole T) Y‖^2)) by
    simpa only [one_mul,Real.sqrt_sq (norm_nonneg _)] using this
  apply sqrt_opt (sq_nonneg _) (sq_nonneg _) zero_le_one
  intro t ht
  have p : (0:ℝ) < t := by exact_mod_cast ht
  have j := ((ix.const_mul (t:ℝ)).add (iy.const_mul (t:ℝ)⁻¹)).div_const 2
  refine (integral_mono i j (fun u => young_pair _ _ p)).trans ?_
  rw [integral_div]
  simp only [Pi.add_apply]
  rw [integral_add (ix.const_mul _) (iy.const_mul _),integral_const_mul,
    integral_const_mul,ex,ey,one_mul]
  exact le_rfl

#print axioms ReconstructedSectors.pkt_sub
#print axioms ReconstructedSectors.young_pair
#print axioms ReconstructedSectors.first_moment
end ReconstructedSectors
