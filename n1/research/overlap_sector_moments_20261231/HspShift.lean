import HspClaim
import TubPair

/-!
# Normalized translation averages preserve vacuum readings
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace SectorMoments

variable {T : Theory} {D : Decomposition T}
variable {v : T.H} {w : ∀ x, (D.F x).H}

theorem heat_mass {κ : ℝ → Test} (hκ : Recon.IsHeat κ) {ε : ℝ} (h : 0 < ε) :
    UnitMass (κ ε) := by
  obtain ⟨β,b,e⟩ := hκ
  have z := e ε h 0
  rw [b 0 (by simp [forwardCone,spaceSq])] at z
  simpa [UnitMass,PoincareRep.symbol] using z

theorem same_mean (h : Fields T) (v : T.H) {f : Test} (m : UnitMass f) :
    ⟪(T.Ω : T.H),Band.smear T.U f v⟫_ℂ = ⟪(T.Ω : T.H),v⟫_ℂ := by
  rw [Band.smear_apply,← integral_inner (T.U.smear_integrable f v)]
  have i (x : E4) : ⟪(T.Ω : T.H), f x • T.U.trans x v⟫_ℂ = f x * ⟪(T.Ω : T.H),v⟫_ℂ := by
    rw [inner_smul_right]
    nth_rewrite 1 [← h.vacuum_trans x]
    rw [(T.U.trans x).inner_map_map]
  simp only [i]
  unfold UnitMass at m
  rw [integral_mul_const,m,one_mul]

theorem smear_sq (h : Fields T) (d : Decomposes D) {X : Combo T} (p : X ∈ cpt T) (f : Test) :
    Integrable (fun a => ‖Band.smear (D.F a).U f (pkt (D.F a) X)‖ ^ 2) D.μ ∧
      (∫ a, ‖Band.smear (D.F a).U f (pkt (D.F a) X)‖ ^ 2 ∂D.μ) =
      ‖Band.smear T.U f (pkt (whole T) X)‖ ^ 2 := by
  obtain ⟨g,hg⟩ := smear_square f
  obtain ⟨i,e⟩ := average_smear h d.average (good_fields d) p g
  simp only [hg] at i e
  rw [integral_complex_ofReal] at e
  unfold pkt
  simp only [Band.smear_apply]
  refine ⟨?_,Complex.ofReal_injective e⟩
  simpa only [RCLike.re_to_complex,Complex.ofReal_re] using i.re

#print axioms SectorMoments.heat_mass
#print axioms SectorMoments.same_mean
#print axioms SectorMoments.smear_sq
end SectorMoments
