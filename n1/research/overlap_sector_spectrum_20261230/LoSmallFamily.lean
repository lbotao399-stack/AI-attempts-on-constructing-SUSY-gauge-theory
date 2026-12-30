import LoCorePath
import LoLocalChart

/-!
# Reconstruct the analytic seed family from real scalar measurements
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory LorentzFirst LorentzRaw
namespace LorentzScalar
variable {T : Theory} {W : Type} {P : Words T W} {K : ℝ → T.H →L[ℂ] T.H}
variable {w : W} {D : Set W}

theorem member (m : Motions P) (f : Functional P K) (d : Core P D) (j : w ∈ D) :
    Small P w := by
  obtain ⟨δ,p,u⟩ := Metric.eventually_nhds_iff.mp (d.local_turn _ j)
  have r (s : ℝ) (h : |s| < δ) : P.turn s w ∈ D := u (by simpa [Real.dist_eq] using h)
  obtain ⟨G,e,c,g⟩ := local_chart m f p (fun s h => d.positive _ (r s h))
  have b : Pairings T G (δ/2) :=
    path (w := w) m f d (fun s h => ⟨r s (by linarith),(g _ h).2⟩)
  refine ⟨d.positive _ j,δ/2/2,half_pos (half_pos p),continuation T G,
    holomorphic c (half_pos p) b,?_⟩
  intro t ht
  rw [real_axis,imaginary_axis,e]
  exact ⟨(g t (by linarith)).1,(g t (by linarith)).2,rfl⟩

theorem small : SmallClaim := by
  intro T W K P D m f d
  refine ⟨fun _ i => member m f d i,?_⟩
  apply Dense.mono _ d.total
  apply Submodule.span_mono
  exact image_mono (fun _ i => member m f d i)

#print axioms LorentzScalar.member
#print axioms LorentzScalar.small
end LorentzScalar
