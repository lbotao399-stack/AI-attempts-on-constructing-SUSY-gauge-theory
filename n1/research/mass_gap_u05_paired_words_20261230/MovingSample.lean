import PairedWords.InsideSite
import PairedWords.JetTable

/-! Reindex the jet reading on the actual lattice, including sites on the seam with zero derivatives. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.ChargeWitness
variable {tr : Trajectory} {k : ℕ}
variable {D : Notes tr} {i : ℕ} {μ : Fin 4} {δ : ℝ} {p q u v w : Word} {A : Set Label}
open scoped ComplexConjugate
variable {𝒰 : Ultrafilter ℕ}
variable {R : ℝ} {V : Label} {f : Test} {v : E4}
open LatticeMove
variable {s : Direction} {N m : ℕ} {z : ScalarMap}

theorem translated_sample (d : Fin 4 → ℤ)
    (hf : InBox tr i f) (hg : InBox tr i (shiftT (latticeVec tr N d) f))
    (x : Site (tr.size i N)) (γ : List (Fin 4)) :
    profile γ (shiftT (latticeVec tr N d) f) (tr.pos i N (shiftSite d x)) =
      profile γ f (tr.pos i N x) := by
  by_cases e : tr.pos i N (shiftSite d x) = tr.pos i N x + latticeVec tr N d
  · rw [profile_shift (v := latticeVec tr N d) (f := f) (fun _ => rfl),e,add_sub_cancel_right]
  have h₁ : tr.pos i N x ∉ tsupport f :=
    fun h => e (site_add d x (hg _ (support_forward h _)))
  have h₂ : tr.pos i N (shiftSite d x) ∉ tsupport (shiftT (latticeVec tr N d) f) := by
    intro h
    have b := hf _ (shiftT_supp h)
    have p := site_add (-d) (shiftSite d x) (by rw [vec_neg,← sub_eq_add_neg]; exact b)
    rw [shifts_comp,add_neg_cancel,shifts_zero,vec_neg,← sub_eq_add_neg] at p
    exact e (sub_eq_iff_eq_add.mp p.symm)
  rw [profile_zero h₁,profile_zero h₂]

theorem translated_table (K : TableFamily tr) (d : Fin 4 → ℤ)
    (hf : InBox tr i f) (hg : InBox tr i (shiftT (latticeVec tr N d) f)) :
    sampleScalar K i N V (shiftT (latticeVec tr N d) f) =
      (tr.a N ^ 4 : ℂ) * ∑ x : Site (tr.size i N), ∑ γ ∈ (K i N).orders V,
        (K i N).entry V (shiftSite d x) γ * profile γ f (tr.pos i N x) := by
  rw [sampleScalar,← Equiv.sum_comp (shiftSite d)]
  simp only [translated_sample d hf hg]

#print axioms PairedWords.translated_sample
#print axioms PairedWords.translated_table

end PairedWords
end
