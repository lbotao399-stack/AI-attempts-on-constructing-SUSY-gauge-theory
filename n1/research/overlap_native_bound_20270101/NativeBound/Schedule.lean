import NativeBound.Finite
import NativeBound.Plateau
import NativeBound.Release

/-! An input list using the logarithmic shell choice and the late factor bound. No final inverse product or subpower bound is supplied. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open NativeFlow
namespace NativeBound

open LatticeGap (Factor wordWeight)
open LatticeDag.Symmetry (coeffL)
variable {tr : Trajectory} {s N r q t d i : ℕ} {w : Width}
variable {A : Design tr}
variable {x : ℝ} {h : ℕ → ℝ}
variable {J : ℕ → ℕ}

structure Schedule (A : Design tr) (x : ℝ) (h : ℕ → ℝ) (J : ℕ → ℕ) : Prop where
  decrease : Antitone tr.a
  large : 1 < x
  sizes : A.w = window decrease large
  fermion : ∀ s, 1 ≤ h s
  late : Tendsto J atTop atTop
  template : ∀ d, Templates A x h d
  localEstimate : ∀ d, ∃ C : ℕ → ℝ,
    (∀ᶠ s in atTop, 2 * C s ≤ ratioAt tr s ^ delay J s) ∧
      ∀ i N (u : A.live d i N), levelTests C (A.q d) (A.run d i N u).after
  raw : ∀ d (k : Slot d), ∃ L : ℝ, 0 ≤ L ∧ ∀ i N (u : A.live d i N),
    ‖rawRead (A.run d i N u).initial (roster d k)‖ ≤ L
  block : ∀ d (a b : Menu true d) (k : Slot (level b)), ∃ L : ℝ, 0 ≤ L ∧
    ∀ i N (u : A.live d i N), ‖readBlock (A.run d i N u).initial a b (basis _ k)‖ ≤ L

theorem Schedule.estimated (a : Schedule A x h J) : Estimated A := by
  intro d
  constructor
  · rw [a.sizes]
    exact width a.decrease a.large
  · obtain ⟨C,e,c⟩ := a.localEstimate d
    refine ⟨C,later a.decrease a.late e,?_⟩
    intro i N u
    rw (occs := .pos [1]) [a.sizes]
    exact steps a.decrease a.large (c i N u)
  · intro k
    obtain ⟨_,p,l⟩ := a.raw d k
    exact (Control.fixed tr p).down l
  · intro j k z
    obtain ⟨_,p,l⟩ := a.block d j k z
    exact (Control.fixed tr p).down l
  · exact (a.template d).prices a.decrease a.large a.fermion
  · exact fun _ _ u => (a.template d).dimension u

end NativeBound

#print axioms NativeBound.Schedule.estimated
