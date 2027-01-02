import SelectedSector.CompactReach
import XuGap.ActualCompactTestDetection

/-! Move the adjoint field onto a smooth orthogonal vector. This
avoids passing a bare unbounded field through a Hilbert-space
limit. Compact test detection then recovers each bounded heat matrix. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


open NativeSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : JointSpectrum H}
variable [CompleteSpace H]
variable {ι : Type} (M : ι → OriginalU06HeatFamily851 S) (Ω : S.resolution.smooth)
variable (adj : ∀ i, ∃ B : OriginalU06HeatFamily851 S, ∀ t : ℝ, 0 < t →
  ∀ x y : H, ⟪x,B.matrix t y⟫_ℂ = conj ⟪y,(M i).matrix t x⟫_ℂ)

include adj in
theorem compact_act (hΩ : S.cut 0 Ω = Ω) (a : Insert ι) {u : S.resolution.smooth}
    (hu : (u:H) ∈ (compactSpan M Ω).topologicalClosure) :
    (a.act M u:H) ∈ (compactSpan M Ω).topologicalClosure := by
  rw [←Submodule.orthogonal_orthogonal_eq_closure] at hu ⊢
  obtain ⟨B,hB⟩ := adj a.i
  let A := originalU06ActualSmear851 B (originalU06CompactConj851 a.f)
  have he (x y : S.resolution.smooth) : ⟪(A y:H),(x:H)⟫_ℂ = ⟪(y:H),(a.act M x:H)⟫_ℂ := by
    rw [←inner_conj_symm,←originalU06ActualSmear_adjoint851 (M a.i) B hB a.f x y,
      inner_conj_symm]
    rfl
  intro v hv
  have ho (w : S.resolution.smooth) (hw : (w:H) ∈ (compactSpan M Ω)ᗮ) :
      ⟪(w:H),(a.act M u:H)⟫_ℂ = 0 := by
    have hy : (A w:H) ∈ (compactSpan M Ω)ᗮ := by
      rw [compact_orthogonal] at hw ⊢
      intro l
      rw [he]
      exact hw (a :: l)
    rw [←he]
    exact Submodule.inner_right_of_mem_orthogonal hy hu
  have hcut (n : ℕ) := compact_spectral M Ω hΩ hv (energySymbol_bounded (n:ℝ))
  have h : ∀ n : ℕ, ⟪S.cut n v,(a.act M u:H)⟫_ℂ = 0 :=
    fun n => ho ((S.input n).includeBand v) (hcut n)
  exact tendsto_nhds_unique ((S.cut_tendsto v).inner tendsto_const_nhds)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (h n).symm))

variable (hΩ : S.cut 0 Ω = Ω)
include hΩ adj

theorem compact_matrix (i : ι) {t : ℝ} (ht : 0 < t) {u : H}
    (hu : u ∈ (compactSpan M Ω).topologicalClosure) :
    (M i).matrix t u ∈ (compactSpan M Ω).topologicalClosure := by
  rw [←Submodule.orthogonal_orthogonal_eq_closure]
  intro v hv
  let A := originalWordHeatMap851 S ht
  have hx : (A u:H) ∈ (compactSpan M Ω).topologicalClosure :=
    compact_read M Ω hΩ hu (originalWordHeatBounded851 ht.le)
  have hy : (A v:H) ∈ (compactSpan M Ω)ᗮ :=
    compact_spectral M Ω hΩ hv (originalWordHeatBounded851 ht.le)
  rw [←originalU06Origin_heat851 _ ht,←originalU06Read_zero851]
  apply actualCompactTest_detect _ (originalU06Read_cont851 (M i) (A v) (A u))
  intro f hf
  have ha := compact_act M Ω adj hΩ ⟨i,f,hf⟩ hx
  rw [←Submodule.orthogonal_orthogonal_eq_closure] at ha
  exact (originalU06ActualSmear_sample851 (M i) f (A v) (A u)).symm.trans
    (Submodule.inner_right_of_mem_orthogonal hy ha)

#print axioms XuGap.SelectedSector.compact_act
#print axioms XuGap.SelectedSector.compact_matrix
end XuGap.SelectedSector
