import PairedWords.LinkGenerator
import PairedWords.CoefficientStar
import PairedWords.CutSupport

/-! A derivative of the test contributes the same normal sign as the corresponding coefficient of the renormalized field. -/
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
open TwistedVacuum
variable {μ : Fin 4} {G : Set Label} {w w' : Word}
open LatticeDag.Symmetry
variable {V : Label}

theorem jet_term (h : EvenBox (tr.size i N)) (hd : 0 < δ) (hw : Strict tr i μ δ G w)
    (hp : p ∈ w) (γ : List (Fin 4)) (x : Site (tr.size i N))
    (U : Config (tr.size i N)) (P : Raw) :
    profile γ (shiftT (delta tr μ N) (reflT μ p.2)) (tr.pos i N (reflect (μ-1) x)) •
      polyAt (tr.a N) U (reflect (μ-1) x) (LatticeDag.Symmetry.sign (μ-1) γ • refl (μ-1) P) =
    linkStar (μ-1) (profile γ (shiftT (delta tr μ N) p.2) (tr.pos i N x) •
      polyAt (tr.a N) (mirror (μ-1) U) x P) := by
  rw [derivative_mirror,map_smul,map_smulₛₗ]
  by_cases e : profile γ (shiftT (delta tr μ N) p.2) (tr.pos i N x) = 0
  · simp only [e,map_zero,mul_zero,zero_smul]
  rw [link_poly (μ-1) h _ _ (right_sample tr i N μ h hd hw hp γ x e),smul_smul,
    mul_right_comm,sign_sq,one_mul]

def covariantAt (D : Notes tr) (i N : ℕ) (μ : Fin 4) (V : Label) : Prop :=
  ∀ γ, D.R.ren i N (D.θ μ V) γ =
    LatticeDag.Symmetry.sign (μ-1) γ • refl (μ-1) (D.R.ren i N V γ)

#print axioms PairedWords.jet_term
#print axioms PairedWords.covariantAt

end PairedWords
end
