import ExactContacts.NodePrecision

/-!
# Simultaneous exponential accuracy on all marks and the massless P divisor
-/

noncomputable section
namespace ExactContacts.Sampling

open scoped Matrix Matrix.L2OpNorm
open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 LatticeGap ExactContacts.Marked
variable {n : ℕ} [NeZero n] {k d : ℕ} {β z r : ℝ} {A B : Op n} {U : Config n}
open XuGap.OriginalMeasure
variable {ε q : ℝ}

def finiteGrid (d : ℕ) (β : ℝ) (x y : Point n) :=
  sample (slotCount n+1) 4 (mixedIntegral d β x y)

def finiteVacuum (n : ℕ) [NeZero n] (d : ℕ) (β : ℝ) :=
  sample (slotCount n+1) 0 (cutIntegral n d β)

theorem finite_grid (p : 0 < q) (v : q ≤ 1) :
    ∃ K : ℕ, 0 < K ∧ ∀ (b : Geometry) (β : ℝ) (l d : ℕ), K*(b.n^4+l) ≤ d →
      let t := (∫ U, Magnetic.gaugeDensity β U ∂linkMeasure b.n)*q^(b.n^4+l)
      |finiteVacuum b.n d β - (Magnetic.vacuum b.n β 0).re| ≤ t ∧
      ∀ x y : Point b.n,
        |finiteGrid d β x y - ∫ U, linkEntry β x y U ∂linkMeasure b.n| ≤ t := by
  obtain ⟨a,u,y⟩ := allocate p v price_ge
  obtain ⟨K,h,g⟩ := probe_precision a u
  refine ⟨K,h,fun b β l d e => ?_⟩
  have w : 0 ≤ (∫ U, Magnetic.gaugeDensity β U ∂linkMeasure b.n) :=
    integral_nonneg (Recon.Flux.density_nonneg _)
  have t (z : ℝ) (s : 0 ≤ z) (r : z ≤ 1) :=
    integrated_error (n:=b.n) (by positivity : 0 ≤ (q/nodePrice)^(b.n^4+l)) β z d
      (fun _ j _ f k => g j l d e f k z s r)
  have c := mul_le_mul_of_nonneg_left (y (b.n^4) l) w
  refine ⟨?_,fun x z => ?_⟩
  · rw [finiteVacuum,←sample_vacuum b (Nat.lt_succ_self _)]
    exact (paid_sample w (by positivity) (by decide) b.n (fun z s r => (t z s r).1)).trans c
  rw [finiteGrid,←entry_table b (Nat.lt_succ_self _),entryTable]
  exact (paid_sample w (by positivity) le_rfl b.n (fun u s r => (t u s r).2 x z)).trans c

end ExactContacts.Sampling
