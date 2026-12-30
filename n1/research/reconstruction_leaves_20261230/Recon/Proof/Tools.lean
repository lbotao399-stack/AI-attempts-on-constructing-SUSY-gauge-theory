import Recon.Stmt.Points
import LatticeGap.Checks.Radial
import GoT.Proof.SymbolBound

/-! # Small tools for the nodes of `Points.lean` and `Fields.lean` -/

noncomputable section

open scoped ContDiff SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

namespace Recon

/-- A function on the closed upper half plane that is zero on the real axis is zero. -/
theorem halfPlane : ∀ u : ℂ → ℂ, ContinuousOn u {z | 0 ≤ z.im} → DifferentiableOn ℂ u {z | 0 < z.im} → (∀ t : ℝ, u t = 0) →
    ∀ z, 0 ≤ z.im → u z = 0 := by
  intro u c d z0
  have up' : ∀ z : ℂ, 0 < z.im → u z = 0 := fun z hz => by
    refine radial_unique (g := u) d (fun s => ?_) hz
    have t : Tendsto (fun ε : ℝ => (s + ε * I : ℂ)) (𝓝[>] 0) (𝓝[{z | 0 ≤ z.im}] (s : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have : Continuous fun ε : ℝ => (s + ε * I : ℂ) := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        have : (0 : ℝ) < ε := hε
        simpa using this.le
    have := (c s (by simp)).tendsto.comp t
    rwa [z0 s] at this
  intro z hz
  rcases hz.eq_or_lt with e | e
  · have : z = (z.re : ℂ) := Complex.ext rfl (by simpa using e.symm)
    rw [this]; exact z0 _
  · exact up' z e

/-- The heat operators do not depend on the choice of `κ`. -/
theorem heatUnique {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareRep H) (sp : U.SpectrumIn forwardCone)
    {κ κ' : ℝ → Test} (hκ : IsHeat κ) (hκ' : IsHeat κ') : ∀ ε > 0, Band.smear U (κ ε) = Band.smear U (κ' ε) := by
  obtain ⟨β, b, e⟩ := hκ
  obtain ⟨β', b', e'⟩ := hκ'
  intro ε h
  ext v
  rw [← sub_eq_zero, ← Band.smear_sub]
  have := GoT.Proof.SymbolBound H U forwardCone Band.isClosed_forwardCone sp (κ ε - κ' ε) 0
    (fun p hp => by rw [Band.symbol_sub, e ε h, e' ε h, b p hp, b' p hp, sub_self, norm_zero]) v
  exact norm_le_zero_iff.mp (by simpa using this)

/-- The points of `step` lie in the tube -/
theorem step_mem {k : ℕ} {z : Fin k → Fin 4 → ℂ} (hz : z ∈ tubeP k) (x : E4) {σ : ℝ} (hσ : 0 < σ) :
    (Fin.cons (up σ x) (upAll σ z) : Fin (k + 1) → Fin 4 → ℂ) ∈ tubeP (k + 1) := by
  intro i j ij
  revert ij
  refine Fin.cases (fun ij => absurd ij (by simp)) (fun j ij => ?_) j
  revert ij
  refine Fin.cases (fun ij => ?_) (fun i ij => ?_) i
  · have : j = 0 := Fin.ext (by simpa using ij.symm)
    subst this
    simp [up, Fin.succ_ne_zero, hσ, pow_pos hσ 2]
  · revert ij
    refine Fin.cases (fun ij => absurd ij (by simp)) (fun j ij => ?_) j
    have ij : i.val + 1 = j.val + 1 := by simpa using ij
    revert ij
    refine Fin.cases (fun ij => ?_) (fun i ij => ?_) i
    · have h := hz 0 j.succ (by simpa using ij)
      simpa [up, upAll, Fin.succ_ne_zero] using h
    · have h := hz i.succ j.succ (by simpa using ij)
      simpa [upAll, Fin.succ_ne_zero] using h

/-- A theory with given `U`, for the use of lemmas about `Theory` -/
def bare (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareRep H) : Theory where
  H := H
  U := U
  Ω := 0
  L := PUnit
  dim := 0
  field := 0
  der := 0
  star := 0
  rot := 1
  δ := 0
  δb := 0
  Q := 0
  Qb := 0
  a := 0
  r := 0
  rb := 0
  φ := 0
  φb := 0
  R := 0
  J := 0
  Jb := 0
  Θ := 0

end Recon
