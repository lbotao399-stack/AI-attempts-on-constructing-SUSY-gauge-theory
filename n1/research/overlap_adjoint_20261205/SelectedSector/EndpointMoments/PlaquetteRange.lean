import Recon.Proof.Partition
import XuGap.ActualU1GaugeAdmissionU01

/-! Use precisely the collar in the original Wilson action. Its
support gives the same small interval for the sum of the plaquette
deficits with either choice of seam. No exceptional set is deleted. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open LatticeGap LatticeDag.Energy ActualFiniteSU2OverlapU01 Recon.Partition
open ActualU1GaugeAdmissionU01 ActualU1GaugeContinuityU01

open scoped Matrix Matrix.L2OpNorm
variable {n : ℕ}

def plaquetteDeficit (p : Site n → Fin 4 → Fin 4 → Mat2) : ℝ :=
  6*(n:ℝ)^4 - action p

def wilsonProduct (β : ℝ) (p : Site n → Fin 4 → Fin 4 → Mat2) : ℝ :=
  ∏ x, ∏ μ, ∏ ν, if μ < ν then plaquetteWeight β (p x μ ν) else 1

theorem six_faces (n : ℕ) (v : ℝ) :
    (∑ _ : Site n, ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then v else 0) =
      6*(n:ℝ)^4 * v := by
  have hc : Fintype.card (Site n) = n^4 := by
    simp only [Site,Fintype.card_prod,Fintype.card_fin]
    ring
  simp only [Finset.sum_const,Finset.card_univ,hc,nsmul_eq_mul,Nat.cast_pow]
  simp (config := {decide := true}) only [Fin.sum_univ_four,if_true,if_false]
  ring

theorem deficit_expansion (p : Site n → Fin 4 → Fin 4 → Mat2) :
    plaquetteDeficit p =
      ∑ x, ∑ μ, ∑ ν, if μ < ν then 1-traceReal (p x μ ν)/2 else 0 := by
  have h := six_faces n 1
  rw [mul_one] at h
  rw [plaquetteDeficit,←h,action]
  simp only [←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ =>
    Finset.sum_congr rfl fun ν _ => ?_
  split_ifs <;> simp

theorem face_deficit {β : ℝ} (u : SU2) (h : plaquetteWeight β (fundamental u) ≠ 0) :
    0 ≤ 1-traceReal (fundamental u)/2 ∧ 1-traceReal (fundamental u)/2 ≤ (1:ℝ)/28800 := by
  have ha := fundamental_trace_le u
  have hb := collar_chord_lt u (right_ne_zero_of_mul h)
  have hc := fundamental_chord_sq u
  have hd := pow_le_pow_left₀ (norm_nonneg _) hb.le 2
  constructor <;> linarith only [ha,hc,hd]

theorem deficit_range {β : ℝ} {p : Site n → Fin 4 → Fin 4 → Mat2}
    (hp : ∀ x μ ν, ∃ v, fundamental v = p x μ ν) (h : wilsonProduct β p ≠ 0) :
    0 ≤ plaquetteDeficit p ∧ plaquetteDeficit p ≤ (n:ℝ)^4 / 4800 := by
  have price (x : Site n) (μ ν : Fin 4) (e : μ < ν) :
      0 ≤ 1-traceReal (p x μ ν)/2 ∧ 1-traceReal (p x μ ν)/2 ≤ (1:ℝ)/28800 := by
    have hx := Finset.prod_ne_zero_iff.mp h x (Finset.mem_univ _)
    have hm := Finset.prod_ne_zero_iff.mp hx μ (Finset.mem_univ _)
    have hv := Finset.prod_ne_zero_iff.mp hm ν (Finset.mem_univ _)
    rw [if_pos e] at hv
    obtain ⟨v,he⟩ := hp x μ ν
    rw [←he] at hv ⊢
    exact face_deficit v hv
  rw [deficit_expansion]
  constructor
  · refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun μ _ =>
      Finset.sum_nonneg fun ν _ => ?_
    split_ifs with e
    · exact (price x μ ν e).1
    · exact le_rfl
  · rw [show (n:ℝ)^4 / 4800 = 6*(n:ℝ)^4*(1/28800) by ring,←six_faces]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun μ _ =>
      Finset.sum_le_sum fun ν _ => ?_
    split_ifs with e
    · exact (price x μ ν e).2
    · exact le_rfl

theorem deficit_continuous {X : Type*} [TopologicalSpace X]
    (p : X → Site n → Fin 4 → Fin 4 → Mat2) (hc : ∀ x μ ν, Continuous fun U => p U x μ ν) :
    Continuous fun U => plaquetteDeficit (p U) := by
  unfold plaquetteDeficit action
  refine continuous_const.sub (continuous_finset_sum _ fun x _ =>
    continuous_finset_sum _ fun μ _ => continuous_finset_sum _ fun ν _ => ?_)
  split_ifs
  · exact (traceReal_continuous.comp (hc x μ ν)).div_const _
  · exact continuous_const

#print axioms XuGap.SelectedSector.plaquetteDeficit
#print axioms XuGap.SelectedSector.wilsonProduct
#print axioms XuGap.SelectedSector.six_faces
#print axioms XuGap.SelectedSector.deficit_expansion
#print axioms XuGap.SelectedSector.face_deficit
#print axioms XuGap.SelectedSector.deficit_range
#print axioms XuGap.SelectedSector.deficit_continuous
end XuGap.SelectedSector
