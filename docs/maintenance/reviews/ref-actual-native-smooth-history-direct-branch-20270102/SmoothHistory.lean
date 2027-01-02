import Paper.Flow

noncomputable section
namespace Paper
open YM YM.CF YM.CF.Py YM.CF.Py.Rate YM.CF.Py.Rate.LocalLimit YM.CF.Vale YM.CF.Scree YM.CF.Skye YM.CF.Fock YM.CF.Cloak YM.Tree Filter Finset
open YM.Push.SectorMeasure (Chi)
open YM.Pressure (temp)
open scoped Topology
open YM.CF.Py.Rate.Branch

variable {P : Setting} {m : ℕ+} {k : ℕ}

/-- The actual existing branch with only its starting correction replaced. -/
abbrev branchFor (H : Ladder P m k)
    (F : ℂ → Pair (Corr (H.side k))) : Branch P.W m k P.x P.N0 :=
  ⟨ActualSpine H.month H.fits.1 H.loom H.freq k, H.month, F⟩

/-- A receipt of the original fixed-point solver. No hard `Pull_P.boot` is assumed. -/
structure SmoothHistory (P : Setting) (m : ℕ+) (k : ℕ) extends Ladder P m k where
  start : ℂ → Pair (Corr (toLadder.side k))
  bet : Bet k
  admitted : (branchFor toLadder start).Bon P.J Chi.canonical P.h P.δ P.delay
  solved : Solved P.P (branchFor toLadder start) 0 bet

namespace SmoothHistory
variable (H : SmoothHistory P m k)
abbrev branch := branchFor H.toLadder H.start
abbrev gram (j : ℕ) := H.branch.gram P.P H.bet j
abbrev density (j : ℕ) := denZ (H.gram j) P.U (H.loom j)
abbrev total (j : ℕ) := partitionZ (H.gram j) P.U (H.loom j)

theorem top :
    H.gram k = construct (H.month.a k) (P.V.L.path 0) P.K.top.clip (vanilla _)
      (H.bet.read k).re (H.start (H.bet.read k)).1 0 :=
  Branch.gram_top P.P H.branch H.bet

theorem same_partition (j : ℕ) (hj : j ≤ k) :
    H.total j = H.total k := by
  have w (u v : ℕ) (p : u ≤ v) (q : v ≤ k) : H.total u = H.total v := by
    induction v with
    | zero => rw [show u=0 by omega]
    | succ v ih =>
      rcases p.eq_or_lt with t|t
      · rw [t]
      · exact (ih (by omega) (by omega)).trans
          (H.admitted.partition P.H H.solved v q)
  exact w j k hj le_rfl

theorem prescribed : (H.gram 0).beta = P.x := by
  change (H.bet.read 0).re = _
  rw [Bon.anchor H.solved,Complex.add_re,Complex.ofReal_re,
    Complex.ofReal_zero,Complex.zero_re,add_zero]

theorem step (j : ℕ) (hj : j<k) :
    ∃ w : Haro.SpaceM, ‖w‖ ≤ P.R0 (P.expected j) ∧
      ∀ᵐ V ∂city (H.side j),
        H.density j V = H.blockStep j (H.gram (j+1)).beta w (H.density (j+1)) V := by
  let a := H.admitted
  let b := H.solved
  let w := H.branch.wave P.P H.bet j
  have z := a.success P.H b.toRealQ j hj (a.paysStep P.H b j hj)
  have e := a.active_law P.H b.toRealQ j hj
  refine ⟨w,e.1,((ae_fleet (H.regular j).2).mono fun V p => ?_)⟩
  have eq := e.2.2.1 V p
  rw [z] at eq
  exact eq

end SmoothHistory
end Paper
end
