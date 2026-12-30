import SmpRank
import SmpMap
import SmpPoint

/-!
# How one good cell limit forces full rank and spans the filtered fields
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel SourcedLimits ReconstructedSectors Module
namespace SectorTests

variable {M : Mixture} {S : Schwinger} {G : Points} {o : Ops}
variable {C : Central M.T} {A : Set (Sample M.T)}
variable {n : ℕ} {L : Coeff n →ₗ[ℂ] Label.dim n}
variable {ι : Type} {f : ι → (M.T.L × ℂ) →ₗ[ℂ] ℂ}

theorem inject (b : Built S G o M) (h : Detects M L f) :
    Function.Injective ((restrictRead b n).comp L) := by
  rw [← LinearMap.ker_eq_bot]
  apply eq_bot_iff.mpr
  intro w e
  have p : restrictRead b n (L w) = 0 := LinearMap.mem_ker.mp e
  apply h w 0
  intro j
  have eq : readout M L (w,0) = 0 := Prod.ext (congrArg Subtype.val p) rfl
  rw [eq,map_zero]

theorem covers (b : Built S G o M) (F : Frame freeM M.T) (h : Detects M L f) :
    finrank ℂ (Coeff n) ≤ finrank ℂ (M.T.dim n) ∧
    Function.Surjective ((restrictRead b n).comp L) := by
  letI := b.spaces.dim_finite n
  have i := inject b h
  have le := LinearMap.finrank_le_finrank_of_injective i
  exact ⟨le,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le.antisymm (cap F n))).mp i⟩

theorem separate (b : Built S G o M) (F : Frame freeM M.T) (h : Detects M L f)
    (V : M.T.L) (hV : V ∈ M.T.dim n) (c : ℂ) (e : ∀ j, f j (V,c) = 0) : V = 0 := by
  obtain ⟨w,hw⟩ := (covers b F h).2 ⟨V,hV⟩
  have g : readout M L (w,c) = (V,c) := Prod.ext (congrArg Subtype.val hw) rfl
  have z : w = 0 := h w c (fun j => by rw [g,e])
  rw [z,map_zero] at hw
  exact congrArg Subtype.val hw.symm

#print axioms SectorTests.inject
#print axioms SectorTests.covers
#print axioms SectorTests.separate
end SectorTests
