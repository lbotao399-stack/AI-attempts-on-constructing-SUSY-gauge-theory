import PairedWords.PolynomialBox
import PairedWords.CutSupport

/-! Union over physical test support enlarged by one lattice unit for each unit of doubled dimension. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.Exchange
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open LatticeMove
variable {tr : Trajectory} {i N d : ℕ} {p q : Mark} {l : Word} {δ : ℝ}
variable {D : Notes tr}

def stencil (tr : Trajectory) (i N : ℕ) (f : Test) (d : ℕ) : Set (Site (tr.size i N)) :=
  {y | ∃ x : Site (tr.size i N), tr.pos i N x ∈ tsupport f ∧ y ∈ patch x d}

theorem stencil_patch {x : Site (tr.size i N)} {f : Test}
    (h : tr.pos i N x ∈ tsupport f) {r : ℕ} (hd : r ≤ d) :
    patch x r ⊆ stencil tr i N f d :=
  fun _ hy => ⟨x,h,patch_raise hd hy⟩

theorem smeared_slots (R : Renormalization tr) (i N : ℕ) {V : Label} (hv : V ∈ Label.dim d)
    (f : Test) (U : Config (tr.size i N)) :
    R.smear i N V f U ∈ localized (stencil tr i N f d) := by
  simp only [Renormalization.smear,Finsupp.sum]
  refine Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun γ _ => ?_)
  by_cases e : tr.pos i N x ∈ tsupport f
  · have hp := poly_box (x := x) (tr.a N) (R.ren_dim i N d V hv γ).1
    exact Submodule.smul_mem _ _ (local_raise (stencil_patch e (Nat.sub_le _ _)) (hp.1 U))
  · rw [profile_zero e,zero_smul]; exact Submodule.zero_mem _

theorem smeared_links (R : Renormalization tr) (i N : ℕ) {V : Label} (hv : V ∈ Label.dim d)
    (f : Test) (U W : Config (tr.size i N)) (h : OnLinks (stencil tr i N f d) U W) :
    R.smear i N V f U = R.smear i N V f W := by
  simp only [Renormalization.smear,Finsupp.sum]
  refine Finset.sum_congr rfl fun x _ => congrArg (_ • ·) (Finset.sum_congr rfl fun γ _ => ?_)
  by_cases e : tr.pos i N x ∈ tsupport f
  · exact congrArg (_ • ·) ((poly_box (x := x) (tr.a N) (R.ren_dim i N d V hv γ).1).2 U W
      (h.restrict (stencil_patch e (Nat.sub_le _ _))))
  · simp only [profile_zero e,zero_smul]

#print axioms PairedWords.stencil
#print axioms PairedWords.stencil_patch
#print axioms PairedWords.smeared_slots
#print axioms PairedWords.smeared_links

end PairedWords
end
