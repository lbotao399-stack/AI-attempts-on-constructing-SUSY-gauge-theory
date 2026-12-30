import XuGap.RealCutoff
import XuGap.VacuumCut

/-! A countable scalar test for the absence of every state
in the half-open interval (0,d], including a possible top atom. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} {d e : ℝ}

theorem band_square (S : JointSpectrum H) (hd : 0 ≤ d) (x : H) :
    (⟪x,S.cut d x-S.cut 0 x⟫_ℂ).re = ‖S.cut d x-S.cut 0 x‖^2 := by
  have he : ⟪S.cut d x-S.cut 0 x,S.cut d x-S.cut 0 x⟫_ℂ =
      ⟪x,S.cut d x-S.cut 0 x⟫_ℂ := by
    rw [inner_sub_left,(S.cut_band d).hermitian,(S.cut_band 0).hermitian,map_sub,map_sub,
      (S.cut_band d).idem,(S.cut_band 0).idem,←ContinuousLinearMap.mul_apply,S.larger _ _ hd,
      ←ContinuousLinearMap.mul_apply,S.nested hd,sub_self,inner_zero_right,sub_zero]
  rw [←he]
  exact inner_self_eq_norm_sq (𝕜:=ℂ) _

theorem dense_read {w : ℕ → H} (hw : Dense (↑(Submodule.span ℂ (range w)) : Set H))
    {A B : H →L[ℂ] H} (he : ∀ i, A (w i) = B (w i)) : A = B := by
  apply ContinuousLinearMap.ext
  intro x
  have hs : (↑(Submodule.span ℂ (range w)) : Set H) ⊆ {x | A x = B x} := by
    intro y hy
    change A y = B y
    change y ∈ Submodule.span ℂ (range w) at hy
    induction hy using Submodule.span_induction with
    | mem z hz => obtain ⟨i,rfl⟩ := hz; exact he i
    | zero => simp
    | add u v _ _ hu hv => rw [map_add,map_add,hu,hv]
    | smul c u _ hu => rw [map_smul,map_smul,hu]
  exact closure_minimal hs (isClosed_eq A.continuous B.continuous) (hw x)

theorem no_energy (S : JointSpectrum H) (hd : 0 ≤ d) :
    S.HP d = 0 ↔ S.cut d = S.cut 0 := by
  constructor
  · intro h
    exact ContinuousLinearMap.ext fun x => S.cut_kernel hd x (by rw [h]; rfl)
  intro h
  have h0 : S.HP 0 = 0 := norm_le_zero_iff.mp (S.HP_bound le_rfl)
  have hz := S.cut_HP d d
  rw [h,S.cut_HP,min_eq_left hd,min_self,h0] at hz
  exact hz.symm

theorem band_test (S : JointSpectrum H) (hd : 0 ≤ d) {w : ℕ → H}
    (hw : Dense (↑(Submodule.span ℂ (range w)) : Set H)) :
    S.HP d = 0 ↔ ∀ i, ‖S.cut d (w i)-S.cut 0 (w i)‖^2 = 0 := by
  rw [no_energy S hd]
  refine ⟨fun he i => by rw [he,sub_self]; simp,fun h => dense_read hw fun i => ?_⟩
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (h i)))

#print axioms XuGap.SelectedSector.band_square
#print axioms XuGap.SelectedSector.dense_read
#print axioms XuGap.SelectedSector.no_energy
#print axioms XuGap.SelectedSector.band_test
end XuGap.SelectedSector
