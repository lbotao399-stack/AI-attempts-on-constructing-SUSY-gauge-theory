import TargetWindowComparison.Estimate
import TargetShortDistance.Fermions

/-! One fixed grid for the four insertions and the six restricted pairs. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

variable {s : Scales}

def strength4 (j : (Field → ℂ) →ₗ[ℂ] V) (Z : Rotation) (n : ℕ) (i : Fin 4) :=
  j (odd (magneticRow Z) n i)

def strength2 (j : (Field → ℂ) →ₗ[ℂ] V) (Z : Rotation) (i k : Fin 4) (n : ℕ) : Fin 2 → V :=
  ![strength4 j Z n i,strength4 j Z n k]

structure FourTests (o : Ops V) (G : Points V) (j : (Field → ℂ) →ₗ[ℂ] V)
    (s : Scales) (Z : Rotation) (b : ℂ) (c : ℝ) : Prop where
  mean4 : Ordinary G s (Chart.direct centre) (strength4 j Z) (free4 (magneticK b) (spinK c))
  double8 : Crossed o G s 4 (Chart.direct centre) (strength4 j Z) (strength4 j Z)
    (free4 (magneticK b) (spinK c)) (free4 (magneticK b) (spinK c))
  mean2 : ∀ i k, i < k → Ordinary G s (Chart.direct (slice i k)) (strength2 j Z i k)
    (free2 (magneticK b) (spinK c))
  double4 : ∀ i k, i < k → Crossed o G s 4 (Chart.direct (slice i k)) (strength2 j Z i k)
    (strength2 j Z i k) (free2 (magneticK b) (spinK c)) (free2 (magneticK b) (spinK c))

variable {Z : Rotation} {b : ℂ} {c : ℝ}

theorem pair_layout (p : ℕ) {i k : Fin 4} (h : i < k) :
    Layout 4 ((Chart.direct (slice i k)).profile p) := by
  have e : (Chart.direct (slice i k)).profile p = ![window p i,window p k] := by
    funext j
    fin_cases j <;> rfl
  rw [e]
  exact Layout.two (window_sep p h) (window_bound p _) (window_bound p _)

theorem FourTests.defect (H : FourTests o G j s Z b c) (E : Away G)
    (hb : b ≠ 0) (hc : c ≠ 0) : WickClaim o G j := by
  have u := magnetic_axis b
  have v := spin_axis (c:ℂ)
  have h := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hc)
  obtain ⟨p,hp⟩ := (profile_defect u v hb h).exists
  refine ⟨odd (magneticRow Z),fun n => tests s n (window p),_,_,only_odd _,
    fun n _ _ e => pack_sep s n (window_sep p e),?_,?_,hp⟩
  · exact settle_window E (a := Chart.direct centre) windows (near4 u v) H.mean4 H.double8 p
  intro i k e
  exact settle_window E (fun p => pair_layout p e) (near2 u v e)
    (H.mean2 i k e) (H.double4 i k e) p

end
end TargetReconstruction.ShortTest
