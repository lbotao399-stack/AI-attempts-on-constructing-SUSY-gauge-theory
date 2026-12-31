import LatticeMove.Reflected
import LatticeMove.Grid

/-!
# The mean of a local polynomial is a single number

For any specified source site and target site use their integer
coordinate difference. The full move includes the seam signs, but
the chosen source travels to the target without one wrap.
-/

noncomputable section
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap LatticeDag LatticeDag.Symmetry LatticeMove
namespace SectorGap.SiteMean

variable {n : ℕ} [NeZero n]

theorem between (x y : Site n) : ∃ τ : Move n, τ.site x = y ∧ τ.sgn x = 1 := by
  let d : Fin 4 → ℤ := fun μ => (coord y μ).val - ((coord x μ).val : ℤ)
  have h (μ : Fin 4) :
      0 ≤ ((coord x μ).val : ℤ) + d μ ∧ ((coord x μ).val : ℤ) + d μ < n := by
    have := (coord y μ).isLt
    unfold d
    omega
  obtain ⟨s,e⟩ := translate_inner h
  refine ⟨translate d, site_ext fun μ => Fin.ext ?_, s⟩
  apply Int.ofNat_inj.mp
  rw [e μ]
  unfold d
  ring

def reading (n : ℕ) [NeZero n] (a β m : ℝ) (P : Raw) : ℂ :=
  expect (n := n) β m fun U => polyAt a U (0,0,0,0) P

theorem local_value (a β m : ℝ) (P : Raw) (y : Site n) :
    expect β m (fun U => polyAt a U y P) = reading n a β m P := by
  let x : Site n := (0,0,0,0)
  obtain ⟨τ,e,s⟩ := between x y
  rw [← e]
  have t : (fun U => polyAt a U (τ.site x) P) =
      fun U => τ.sub (polyAt a (τ.cfg U) x P) :=
    funext fun U => τ.polyAt_site a U x s P
  rw [t]
  exact τ.expect_move β m (fun U => polyAt a U x P)

theorem mirror (hn : 2 ≤ n) (a β m : ℝ) (μ : Fin 4) (P : Raw) :
    reading n a β m (refl μ P) = star (reading n a β m P) := by
  let k : Fin n := ⟨1, hn⟩
  let x : Site n := (k,k,k,k)
  have hx : rsgn μ x = 1 := by
    have h : (coord x μ).val ≠ 0 := by fin_cases μ <;> exact Nat.one_ne_zero
    exact if_neg h
  rw [← local_value a β m _ x, ← local_value a β m P (rsite μ x)]
  have e : (fun U => polyAt a U x (refl μ P)) =
      mirO μ (fun U => polyAt a U (rsite μ x) P) :=
    funext fun U => polyAt_refl μ a U hx P
  rw [e,expect_mir]

end SectorGap.SiteMean

#print axioms SectorGap.SiteMean.between
#print axioms SectorGap.SiteMean.local_value
#print axioms SectorGap.SiteMean.mirror
