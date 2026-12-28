import LocalBounds.PairClosure

/-!
A unitary preserving the physical energy projections preserves the
entire smooth domain. Recover its image by assembling the rapid family
of actual shell components and using strong exhaustivity.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose
open Continuum
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 4500

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {S Λ : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : PointFamily m Λ} {w : Momentum} {r : ℝ}
    {n : ℕ} {M : ℝ} {W : ℕ → Ops D}
local notation "OpH" => H →L[ℂ] H

variable {U : H ≃ₗᵢ[ℂ] H}


def Compose.preservesBands (s : Sector D) (U : H ≃ₗᵢ[ℂ] H) :=
  ∀ d : ℝ, 0 ≤ d → ∀ v, s.P d (U v) = U (s.P d v)

theorem Compose.symm_bands (h : preservesBands s U) : preservesBands s U.symm := by
  intro d hd v
  apply U.injective
  rw [← h _ hd,U.apply_symm_apply,U.apply_symm_apply]

theorem Compose.image_panels (h : preservesBands s U) (j : ℕ) (v : H) :
    s.panel j (U v) = U (s.panel j v) := by
  simp only [Sector.panel,Sector.lower,ContinuousLinearMap.sub_apply,map_sub,
    h _ (by positivity : (0:ℝ) ≤ (j:ℝ)+1)]
  split
  · rw [ContinuousLinearMap.zero_apply,ContinuousLinearMap.zero_apply,map_zero]
  · rw [h _ (Nat.cast_nonneg j)]

theorem Compose.image_domain (h : preservesBands s U) (v : D) : U v ∈ D := by
  let y : ℕ → D := fun j => ⟨s.panel j (U v),s.panel_core j _⟩
  have hy (j : ℕ) : y j ∈ s.shell j := by
    rw [s.in_shell]
    exact DFunLike.congr_fun (s.panel_idem j) (U v)
  have rapid : Sector.Rapid y := by
    intro p
    obtain ⟨C,hC⟩ := s.rapid p v
    refine ⟨max 0 C,le_max_left _ _,fun j => ?_⟩
    change (1+(j:ℝ))^p * ‖s.panel j (U v)‖ ≤ _
    rw [image_panels h,U.norm_map]
    exact (hC ⟨j,rfl⟩).trans (le_max_right _ _)
  obtain ⟨x,hx⟩ := s.assemble y rapid hy
  have he : (x:H) = U v := by
    refine tendsto_nhds_unique ((s.panels_limit x).congr' (Eventually.of_forall fun n => ?_))
      (s.panels_limit (U v))
    exact Finset.sum_congr rfl fun j _ => hx j
  exact he ▸ x.property

def Compose.coreIso (h : preservesBands s U) : D ≃ₗᵢ[ℂ] D where
  toFun u := ⟨U u,image_domain h u⟩
  invFun u := ⟨U.symm u,image_domain (symm_bands h) u⟩
  left_inv u := Subtype.ext (U.symm_apply_apply u)
  right_inv u := Subtype.ext (U.apply_symm_apply u)
  map_add' u v := Subtype.ext (map_add U (u:H) (v:H))
  map_smul' c u := Subtype.ext (map_smul U c (u:H))
  norm_map' u := U.norm_map u

theorem Compose.trunc_iso (h : preservesBands s U) (i : ℕ) (v : D) :
    coreIso h (s.trunc i v) = s.trunc i (coreIso h v) := by
  simp only [Sector.trunc,map_sum]
  exact Finset.sum_congr rfl fun j _ => Subtype.ext (image_panels h j v).symm

def Compose.translationIso (m : Motion s) (x : Spacetime) : H ≃ₗᵢ[ℂ] H where
  toFun := m.U (-x)
  invFun := m.U x
  left_inv u := by
    rw [← ContinuousLinearMap.mul_apply,← m.add,add_neg_cancel,m.zero,ContinuousLinearMap.one_apply]
  right_inv u := by
    rw [← ContinuousLinearMap.mul_apply,← m.add,neg_add_cancel,m.zero,ContinuousLinearMap.one_apply]
  map_add' := map_add _
  map_smul' := map_smul _
  norm_map' := m.unit_norm _

theorem Compose.translation_bands (m : Motion s) (x : Spacetime) :
    preservesBands s (translationIso m x) :=
  fun _ hd v => DFunLike.congr_fun (ambient_reduce m hd (-x)).eq v

#print axioms XuGap.Compose.symm_bands
#print axioms XuGap.Compose.image_panels
#print axioms XuGap.Compose.image_domain
#print axioms XuGap.Compose.trunc_iso
#print axioms XuGap.Compose.translation_bands
end XuGap
