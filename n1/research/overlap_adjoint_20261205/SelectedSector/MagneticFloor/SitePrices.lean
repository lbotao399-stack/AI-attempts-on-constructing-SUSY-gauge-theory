import SelectedSector.OrderedRead
import XuGap.ActualFiniteSU2OverlapU01

/-! Assign each insertion to its terminal lattice site.
Charge the actual input norm. Sum the site estimates once and
retain the exponent in the number of physical lattice sites. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open ActualFiniteSU2OverlapU01 (Site)
variable {n k : ℕ} {C : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem site_price (site : Fin k → Site n) (p : Fin k → ℝ)
    (h : ∀ y, ∑ i, (if site i = y then p i else 0) ≤ C) :
    ∑ i, p i ≤ C * (n:ℝ)^4 := by
  have ht := Finset.sum_le_sum (s:=Finset.univ) (fun y _ => h y)
  rw [Finset.sum_comm] at ht
  have hc : Fintype.card (Site n) = n^4 := by
    simp only [Site,Fintype.card_prod,Fintype.card_fin]
    ring
  simpa only [Finset.sum_ite_eq,Finset.mem_univ,if_true,Finset.sum_const,Finset.card_univ,
    hc,nsmul_eq_mul,Nat.cast_pow,mul_comm _ C] using ht

theorem read_volume {B : ℝ} (p : OrderedRead E 1 B) (v : E) (site : Fin p.k → Site n)
    (h : ∀ y, ∑ i, (if site i = y then p.w i * ‖v‖ else 0) ≤ C) :
    ‖p.value v‖ ≤ Real.exp (C * (n:ℝ)^4) := by
  letI := p.ring
  letI := p.alg
  letI := p.unit
  have a (m : ℕ) : ‖p.series m‖ ≤ 1 * ((∑ i, p.w i)^m/(m.factorial:ℝ)) :=
    ordered_series_price p.w p.read p.entry p.pos le_rfl zero_le_one p.bound p.letter m
  have b := bra_bound (norm_nonneg v) le_rfl a (p.converges v)
  rw [one_mul] at b
  refine b.trans (Real.exp_le_exp.mpr ?_)
  rw [Finset.sum_mul]
  exact site_price site _ h

def fromSites (C : ℝ) (n : ℕ) (u : ℂ) : Prop :=
  ∃ E : Type, ∃ G : NormedAddCommGroup E, letI := G
    ∃ H : NormedSpace ℂ E, letI := H
      ∃ B : ℝ, ∃ p : OrderedRead E 1 B, ∃ v : E, ∃ site : Fin p.k → Site n,
        (∀ y, ∑ i, (if site i = y then p.w i * ‖v‖ else 0) ≤ C) ∧ p.value v = u

theorem fromSites.bound {u : ℂ} (h : fromSites C n u) : ‖u‖ ≤ Real.exp (C * (n:ℝ)^4) := by
  obtain ⟨E,G,H,B,p,v,site,ht,rfl⟩ := h
  letI := G
  letI := H
  exact read_volume p v site ht

#print axioms XuGap.SelectedSector.site_price
#print axioms XuGap.SelectedSector.read_volume
#print axioms XuGap.SelectedSector.fromSites
#print axioms XuGap.SelectedSector.fromSites.bound
end XuGap.SelectedSector
