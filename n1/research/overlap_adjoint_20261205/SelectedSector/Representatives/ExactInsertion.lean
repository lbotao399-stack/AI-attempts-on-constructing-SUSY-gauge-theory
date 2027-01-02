import SelectedSector.LowReplacement

/-! Equality inside every finite word, retaining the noncommuting
order on both sides. These are identities before any limit. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open LatticeGap LatticeDag.Symmetry LatticeDag.OneMap
open LatticeDag LatticeGap.Xi GoT
open ActualFiniteSU2OverlapU01
variable {tr : Trajectory} {R S : Renormalization tr} {n : ℕ} [NeZero n]

theorem null_product {ι : Type*} (F G : ι → Obs n)
    (h : ∀ y, F y - G y ∈ Exchange.null n) (w : List ι) :
    (w.map F).prod - (w.map G).prod ∈ Exchange.null n := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons]
    have a := Exchange.null_mul_right (h x) (xs.map F).prod
    have b := Exchange.null_mul_left ih (G x)
    rw [sub_mul] at a
    rw [mul_sub] at b
    have k := add_mem a b
    rwa [sub_add_sub_cancel] at k

theorem insertion_null (Φ : Raw →ₐ[ℂ] Obs n) (odd : MassLift.OddValues Φ)
    {P : Raw} (hp : P ∈ polyDim 6) (hz : classicalZero.mkQ P = 0) :
    Φ P ∈ Exchange.null n := by
  have h := MassLift.replace_at Φ odd hp (zero_mem _) (MassLift.class_test
    (hz.trans (map_zero classicalZero.mkQ).symm))
  rwa [map_zero,sub_zero] at h

theorem LowReplacement.insert (h : LowReplacement R S) (i N : ℕ) (V : Label)
    (c : List (Fin 4) → ℂ) (Φ : Raw →ₐ[ℂ] Obs n) (L : Obs n →ₗ[ℂ] Obs n)
    (hz : ∀ P ∈ polyDim 6, classicalZero.mkQ P = 0 → L (Φ P) ∈ Exchange.null n) :
    L ((S.ren i N V).sum (fun γ P => c γ • Φ P) -
      (R.ren i N V).sum (fun γ P => c γ • Φ P)) ∈ Exchange.null n := by
  obtain ⟨P,hp,he,e⟩ := h.same i N V
  rw [sub_eq_iff_eq_add.mp e,Finsupp.sum_add_index' (by simp) (by simp [smul_add]),
    add_sub_cancel_right,Finsupp.sum_single_index (by simp),map_smul]
  exact Submodule.smul_mem _ _ (hz P hp he)

theorem LowReplacement.on_links (h : LowReplacement R S) (i N : ℕ)
    (V : Label) (f : Test) (U : Config (tr.size i N))
    (L : Obs (tr.size i N) →ₗ[ℂ] Obs (tr.size i N))
    (hz : ∀ x, ∀ P ∈ polyDim 6, classicalZero.mkQ P = 0 →
      L (polyAt (tr.a N) U x P) ∈ Exchange.null (tr.size i N)) :
    L (S.smear i N V f U - R.smear i N V f U) ∈ Exchange.null (tr.size i N) := by
  rw [Renormalization.smear,Renormalization.smear,← Finset.sum_sub_distrib,map_sum]
  apply Submodule.sum_mem
  intro x _
  rw [← smul_sub,map_smul]
  exact Submodule.smul_mem _ _ (h.insert i N V (fun γ => profile γ f (tr.pos i N x))
    (polyAt (tr.a N) U x) L (hz x))

theorem LowReplacement.smear (h : LowReplacement R S) (i N : ℕ)
    (V : Label) (f : Test) (U : Config (tr.size i N)) :
    S.smear i N V f U - R.smear i N V f U ∈ Exchange.null (tr.size i N) :=
  h.on_links i N V f U LinearMap.id fun _ _ hp hz =>
    insertion_null _ (fun α j => Exchange.polyAt_par (MassLift.odd_letter α j) _ _ _) hp hz

#print axioms XuGap.SelectedSector.null_product
#print axioms XuGap.SelectedSector.insertion_null
#print axioms XuGap.SelectedSector.LowReplacement.insert
#print axioms XuGap.SelectedSector.LowReplacement.on_links
#print axioms XuGap.SelectedSector.LowReplacement.smear
end XuGap.SelectedSector
