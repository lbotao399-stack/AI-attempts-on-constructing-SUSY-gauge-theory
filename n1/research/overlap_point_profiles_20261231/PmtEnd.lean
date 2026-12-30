import PmtClaim
import ThrTime

/-!
# An upper comparison for fixed integer separations controls all tolerances
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace PointProfiles

open SectorMoments
variable {G : Points} {o : Ops} {n m p : ℕ}

theorem comparison : ComparisonClaim := by
  intro G o c n
  obtain ⟨m,p,P,s,A,h,H,nr,ip,cp,R,K,hK,a⟩ := c n
  refine ⟨m,p,P,s,A,h,fun i j => ⟨(a i j).1,?_⟩⟩
  intro ε hε
  obtain ⟨y,hy,b⟩ := (a i j).2
  have l := HeatLimit.long_time R hK y
  rw [hy] at l
  obtain ⟨k,hk⟩ := (l.eventually (gt_mem_nhds
    (show ‖A i j‖ ^ 2 < ‖A i j‖ ^ 2 + ε from lt_add_of_pos_right _ hε))).exists
  exact ⟨(k:ℝ)+1,by positivity,b k _ hk⟩

theorem close_error {f : ℝ → ℕ → ℝ} {w : ℕ → ℂ} {z : ℂ} (b : Close f z)
    (a : Tendsto w atTop (𝓝 z)) (ε : ℝ) (hε : 0 < ε) :
    ∃ d > 0, ∀ᶠ q in atTop, f d q - ‖w q‖ ^ 2 < ε := by
  obtain ⟨d,hd,l⟩ := b (ε/2) (half_pos hε)
  have lo := (a.norm.pow 2).eventually
    (lt_mem_nhds (show ‖z‖ ^ 2 - ε/2 < ‖z‖ ^ 2 from sub_lt_self _ (half_pos hε)))
  refine ⟨d,hd,?_⟩
  filter_upwards [l,lo] with q hq kq
  linarith

#print axioms PointProfiles.comparison
#print axioms PointProfiles.close_error
end PointProfiles
