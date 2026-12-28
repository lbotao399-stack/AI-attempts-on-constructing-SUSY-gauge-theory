import XuGap.BoundedForm
import XuGap.RecoverCentered
import XuGap.SpinOnBand

/-!
# Removal of zero transfer for a bounded centered local operator

Compact testing occurs before commuting with a fixed distant word.
The argument needs only strong continuity on the full Hilbert space.
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped SchwartzMap InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {T : VacuumTranslations H}
  {Y : Momentum → H →L[ℂ] H} (a : BoundedOrbit Y)

def BoundedOrbit.test (g : CompactTransfer) (τ : ℝ) (x : Momentum) : Module.End ℂ H where
  toFun v := ∫ y, g.f y • Y (x + shellShift τ y) v
  map_add' v w := by
    simp_rw [map_add,smul_add]
    exact integral_add (a.spatial_test g x τ v) (a.spatial_test g x τ w)
  map_smul' z v := by
    simp only [map_smul,smul_comm _ z,integral_smul,RingHom.id_apply]

theorem BoundedOrbit.element (g : CompactTransfer) (τ : ℝ) (x : Momentum) (u v : H) :
    ⟪u,a.test g τ x v⟫_ℂ = spaceSmear g.f (fun y => a.point.read y u v) τ x := by
  have h := (innerSL ℂ u).integral_comp_comm (a.spatial_test g x τ v)
  simp only [map_smul,smul_eq_mul] at h
  exact h.symm

structure Prepared (T : VacuumTranslations H) (Y : Momentum → H →L[ℂ] H) where
  orbit : BoundedOrbit Y
  center : ∀ x, ⟪T.vac,Y x T.vac⟫_ℂ = 0
  cov : ∀ x y, Y (x+y) T.vac = T.U x (Y y T.vac)
  pool : Set (H →L[ℂ] H)
  total : Dense ((fun W : H →L[ℂ] H => W T.vac) '' pool)
  far : ∀ W ∈ pool, ∀ K : Set Momentum, IsCompact K →
    ∀ᶠ j : ℕ in atTop, ∀ x ∈ K, Commute (Y (spaceRay j + x)) W

def preparedKet (W : H →L[ℂ] H) : LocalKet H :=
  ⟨W.toLinearMap,W.toLinearMap,(ContinuousLinearMap.adjoint W).toLinearMap⟩

variable (b : Prepared T Y)

theorem Prepared.remote {W : H →L[ℂ] H} (hw : W ∈ b.pool)
    (g : CompactTransfer) (τ : ℝ) (x : Momentum) :
    ∀ᶠ j : ℕ in atTop,
      b.orbit.test g τ (spaceRay j+x) * W.toLinearMap =
      W.toLinearMap * b.orbit.test g τ (spaceRay j+x) := by
  have hc : Continuous (fun y => x + shellShift τ y) :=
    continuous_const.add (shellShift_cont τ)
  filter_upwards [b.far W hw _ (g.compact.image hc)] with j hj
  apply LinearMap.ext
  intro v
  change (∫ y, g.f y • Y (spaceRay j + x + shellShift τ y) (W v)) =
    W (∫ y, g.f y • Y (spaceRay j + x + shellShift τ y) v)
  rw [← W.integral_comp_comm (b.orbit.spatial_test g _ τ v)]
  apply integral_congr_ae
  filter_upwards with y
  rw [map_smul,add_assoc]
  by_cases hy : g.f y = 0
  · simp [hy]
  · exact congrArg (fun u => g.f y • u)
      (congrArg (fun W : H →L[ℂ] H => W v) (hj _ ⟨y,subset_closure hy,rfl⟩).eq)

def Prepared.localData : CenteredLocal T b.orbit.point where
  embed := LinearMap.id
  vac := T.vac
  omega := rfl
  words := preparedKet '' b.pool
  dense v := by
    obtain ⟨a,ha,hv⟩ := mem_closure_iff_seq_limit.mp (b.total v)
    choose W hw he using ha
    refine ⟨fun j => preparedKet (W j),fun j => ⟨_,hw j,rfl⟩,?_⟩
    simp_rw [singlePiece_p]
    rw [← tendsto_iff_norm_sub_tendsto_zero]
    exact hv.congr' (Eventually.of_forall (fun j => (he j).symm))
  adjoint := by
    rintro _ ⟨W,_,rfl⟩ u v
    exact (ContinuousLinearMap.adjoint_inner_left W _ _).symm
  compact g τ _ := by
    refine ⟨b.orbit.test g τ, b.orbit.element g τ,?_,?_,?_⟩
    · rw [LinearMap.id_apply,LinearMap.id_apply,b.orbit.element]
      change (∫ y, g.f y * ⟪T.vac,Y (0 + shellShift τ y) T.vac⟫_ℂ) = 0
      simp [b.center]
    · intro x
      change (∫ y, g.f y • Y (x + shellShift τ y) T.vac) =
        T.U x (∫ y, g.f y • Y (0 + shellShift τ y) T.vac)
      rw [← (T.U x).integral_comp_comm (b.orbit.spatial_test g 0 τ T.vac)]
      apply integral_congr_ae
      filter_upwards with y
      rw [map_smul,zero_add,b.cov]
    · rintro _ ⟨W,hw,rfl⟩ x
      exact b.remote hw g τ x

def Prepared.cut {P : H →L[ℂ] H} (hp : ∀ u v, ⟪P u,v⟫_ℂ = ⟪u,P v⟫_ℂ)
    {A : Momentum → H →L[ℂ] H} (h : RegularBand A)
    (he : ∀ x, A x = compressed P (Y x)) :
    CenteredBand T b.orbit.point A where
  field := b.localData
  regular := h
  left := P
  right := P
  realize x u v := by
    rw [he]
    exact (hp u (Y x (P v))).symm

#print axioms XuGap.BoundedOrbit.element
#print axioms XuGap.Prepared.remote

end XuGap
