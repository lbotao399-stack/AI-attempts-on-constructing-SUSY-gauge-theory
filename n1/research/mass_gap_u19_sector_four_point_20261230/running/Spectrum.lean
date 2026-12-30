import SectorRunning.Family
import SectorRunning.Window

/-! Ordinary two-point spectral representation, before any short-distance or sector limit. -/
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

def smear {k : ℕ} (F : (Fin k → Fin 4 → ℂ) → ℂ) (f : Fin k → Test) : ℂ :=
  ∫ x : Fin k → E4, F (euclid x) * ∏ j, f j (x j)

structure Two (T : Theory) where
  G : T.L →ₗ[ℂ] T.L →ₗ[ℂ] AnalyticPair
  cont : ∀ v w, Continues T ![v,w] (G v w)
  value : T.L → ℂ
  means : ∀ v h, mean T (T.field v h) = value v * ∫ x, h x
  spectral : ∀ (W : T.L) (d : ℝ), 0 < d → ∃ μ : Measure Plane,
    (∀ᵐ x ∂μ, 0 ≤ x.2 ∧ x.2 ≤ x.1) ∧
    (∀ x y u : ℝ, 0 < u → y - x = d * u →
      Laplace μ (heat u) (G (T.star W) W (euclid ![timePoint x,timePoint y]))) ∧
    ∀ (r : ℝ) (P : ProfilesAt r d), ∃ b : Disk r,
      ∀ two side, Laplace μ (b.weight (distance two) side)
        (smear (G (T.star W) W) (P.row two side).f)

def TwoPoint : Prop :=
  ∀ T : Theory, Fields T → T.U.SpectrumIn forwardCone → Nonempty (Two T)

def Two.data (K : Two T) (V : Six → T.L) : PairData T V where
  G p q := K.G (V p) (V q)
  cont p q := K.cont (V p) (V q)
  v p := K.value (V p)
  means p := K.means (V p)

def Two.observed (K : Two T) (V : Six → T.L) {r d : ℝ} (P : ProfilesAt r d) : Smears ℂ :=
  fun two p q i side =>
    let W := mix V d p q (phase i)
    smear (K.G (T.star W) W) (P.row two side).f

theorem Two.encloses (K : Two T) (V : Six → T.L) (hv : ∀ p, T.star (V p) = V p)
    {r d : ℝ} (P : ProfilesAt r d) : Encloses (K.data V) r d (K.observed V P) := by
  intro two p q i x y u he hu
  let W := mix V d p q (phase i)
  obtain ⟨μ,hμ,ht,hs⟩ := K.spectral W d P.spacing
  obtain ⟨b,hb⟩ := hs r P
  refine ⟨b,μ,hμ,?_,hb two⟩
  have hp : 0 < u := by
    have hr := P.radius.2
    have hl := (abs_le.mp hu).1
    cases two <;> norm_num [distance] at hl <;> linarith
  have h := ht x y u hp he
  unfold W at h
  rw [adjoint_mix hv, expand_mix] at h
  exact h

#print axioms SectorRunning.smear
#print axioms SectorRunning.Two
#print axioms SectorRunning.TwoPoint
#print axioms SectorRunning.Two.data
#print axioms SectorRunning.Two.observed
#print axioms SectorRunning.Two.encloses

end SectorRunning
end
