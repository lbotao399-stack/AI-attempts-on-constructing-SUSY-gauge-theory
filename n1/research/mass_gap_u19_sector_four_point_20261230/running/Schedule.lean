import SectorRunning.Choice
import SectorRunning.Reference

/-! From fixed normalized Euclidean profiles to one table in the programme. -/
noncomputable section
namespace SectorRunning
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}
open SectorFourth
open scoped Classical
variable {M : Mixture}
variable {P : Programme} {tr tr' : Trajectory} {R : Renormalization tr} {R' : Renormalization tr'}

structure Family (M : Mixture) where
  A : Axes M
  l : Levels
  r : ℕ → ℝ
  small : Tendsto r atTop (𝓝 0)
  tests : ∀ k (_h : ℕ) fast n, ProfilesAt (r k) (l.d fast n)
  shift : ∀ k h fast n, (tests k h fast n).shift = (h:ℝ) + 1
  fixed : ∀ k h fast n, (tests k h fast n).base = (tests k 0 false 0).base

def Family.probe (Y : Family M) (j : Index) (k h n : ℕ) : Probe :=
  let (fast,two,p,q,i,side) := j
  ⟨(Y.tests k h fast n).row two side, bra Y.A (Y.l.d fast n) p q i, ket Y.A (Y.l.d fast n) p q i⟩

def Smooth (Y : Family M) (S : Schwinger) : Prop :=
  ∀ j, ThreeLimits (fun k h n => (Y.probe j k h n).values S) (aim j)

theorem Smooth.batch {Y : Family M} {S : Schwinger} (h : Smooth Y S) :
    ∃ B : Batch M, Fits B S := by
  have hs (k : ℕ) : ∀ᶠ n in atTop, |Y.l.d true n / Y.l.d false n| ≤ Y.r k := by
    have ha := Y.l.ratio.abs
    rw [abs_zero] at ha
    exact ha.eventually (ge_mem_nhds (Y.tests k 0 false 0).radius.1)
  obtain ⟨k,u,n,_,_,hn,he,hf⟩ := choose_common h hs
  let B : Batch M := ⟨Y.A,Y.l.sub hn,Y.r ∘ k,he,fun f m => Y.tests (k m) (u m) f (n m)⟩
  refine ⟨B,(fits_iff S B).mpr fun j => ?_⟩
  exact hf j

#print axioms SectorRunning.Family
#print axioms SectorRunning.Family.probe
#print axioms SectorRunning.Smooth
#print axioms SectorRunning.Smooth.batch

end SectorRunning
end
