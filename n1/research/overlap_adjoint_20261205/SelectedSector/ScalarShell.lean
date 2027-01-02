import XuGap.NativeRingNeutralRank947
import SelectedSector.WardBound

/-! Use exactly the same neutral scalar projection and normalized dotted
charge in the periodic rotation test and the directional collision. -/
noncomputable section
open Set Filter Topology
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

variable {E F Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [AddCommGroup Y] [Module ℂ Y]

open XuGap.NativeRingNeutralRank947

/-- Restrict the physical primitive by its image. No scalar preimage in
an unrelated quotient is allowed. -/
def scalarImage (b : Y →ₗ[ℂ] E) (neutral : Submodule ℂ E) :
    neutral.comap b →ₗ[ℂ] neutral where
  toFun y := ⟨b y,y.property⟩
  map_add' x y := Subtype.ext (map_add b (x:Y) (y:Y))
  map_smul' c y := Subtype.ext (map_smul b c (y:Y))

/-- Physical dimension and shell inputs of the original scalar rank theorem. -/
structure ScalarShell (b : Y →ₗ[ℂ] E) (q : E →ₗ[ℂ] F) (neutral : Submodule ℂ E) where
  E0 : Type
  [add : AddCommGroup E0]
  [scalar : Module ℂ E0]
  T : Submodule ℂ (Fin 3 → ℂ)
  hT : Module.finrank ℂ T = 2
  forbidden : ∀ t ∈ T, (-4 : ℂ) * t 1 = 0
  L : (Fin 3 → ℂ) →ₗ[ℂ] E0
  S2 : E0
  B0 : Submodule ℂ E0
  Z0 : Submodule ℂ E0
  B_lim : Submodule ℂ E0
  Z_lim : Submodule ℂ E0
  linear : L pureU = (-6 : ℂ) • S2
  hits : ∀ t ∈ T, L t ∈ B_lim
  free : Z0 = B0 ⊔ ℂ ∙ S2
  incl : B0 ≤ B_lim
  bz : B_lim ≤ Z_lim
  z : Z_lim ≤ Z0
  square : q.comp b = 0
  imageRank : Module.finrank ℂ B_lim = Module.finrank ℂ (LinearMap.range (scalarImage b neutral))
  kernelRank : Module.finrank ℂ Z_lim = Module.finrank ℂ (LinearMap.ker (q.comp neutral.subtype))

variable {b : Y →ₗ[ℂ] E} {q : E →ₗ[ℂ] F} {neutral : Submodule ℂ E}

theorem ScalarShell.scalar_exact (A : ScalarShell b q neutral)
    (x : E) (hx : x ∈ neutral) (h : q x = 0) : ∃ y, b y = x := by
  letI := A.add
  letI := A.scalar
  have hz : (q.comp neutral.subtype).comp (scalarImage b neutral) = 0 := by
    apply LinearMap.ext
    intro y
    exact LinearMap.congr_fun A.square (y:Y)
  obtain ⟨y,hy⟩ := (actual_neutral_exact_from_shells A.T A.hT A.forbidden A.L A.S2
    A.B0 A.Z0 A.B_lim A.Z_lim A.linear A.hits A.free A.incl A.bz A.z
    (scalarImage b neutral) (q.comp neutral.subtype) hz A.imageRank A.kernelRank).2 ⟨x,hx⟩ h
  exact ⟨y,congrArg Subtype.val hy⟩

#print axioms XuGap.SelectedSector.scalarImage
#print axioms XuGap.SelectedSector.ScalarShell
#print axioms XuGap.SelectedSector.ScalarShell.scalar_exact
end XuGap.SelectedSector
