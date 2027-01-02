import SelectedSector.MatrixLift
import SelectedSector.WordFlux

/-! The weak input uses the primary variations on unquotiented
words and just one spacetime point. Neither the adjoint on the
completed space nor a graded commutator occurs in this input. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


open NativeSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : JointSpectrum H}
variable [CompleteSpace H]
variable {V : Type} [AddCommGroup V] [Module ℂ V] {D : Variations S V}
variable {M N K : OriginalU06HeatFamily851 S}

def FirstWard (D : Variations S V) (M N : OriginalU06HeatFamily851 S)
    (p : Bool) (q b : Module.End ℂ V) : Prop :=
  ∀ w, Tendsto (fun n =>
    ⟪(D.read (b w):H),M.matrix (originalWordHeatTime851 n) (D.read w)⟫_ℂ +
    (if p then (1:ℂ) else -1) *
      ⟪(D.read w:H),M.matrix (originalWordHeatTime851 n) (D.read (q w))⟫_ℂ -
    ⟪(D.read w:H),N.matrix (originalWordHeatTime851 n) (D.read w)⟫_ℂ) atTop (𝓝 0)

variable {p : Bool} {q b : Module.End ℂ V} {Q B : Module.End ℂ S.resolution.smooth}

omit [CompleteSpace H] in
def AtOrigin (M N : OriginalU06HeatFamily851 S) (p : Bool)
    (Q B : Module.End ℂ S.resolution.smooth) : Prop :=
  ∀ x y, (if p then originalU06Origin851 M (B x) y + originalU06Origin851 M x (Q y)
    else originalU06Origin851 M (B x) y - originalU06Origin851 M x (Q y)) =
      originalU06Origin851 N x y

theorem FirstWard.origin (h : FirstWard D M N p q b)
    (hQ : ActualSeminormRegular S Q) (hB : ActualSeminormRegular S B)
    (hq : ∀ w, Q (D.read w) = D.read (q w)) (hb : ∀ w, B (D.read w) = D.read (b w)) :
    AtOrigin M N p Q B := by
  let A := boundary M
  let C := A.pull hB (ActualSeminormRegular.one S)
  let E := A.pull (ActualSeminormRegular.one S) hQ
  have he : Match D (C.add (E.scale (if p then 1 else -1))) (boundary N) := by
    intro w
    change Tendsto (fun n =>
      ⟪(B (D.read w):H),M.matrix (originalWordHeatTime851 n) (D.read w)⟫_ℂ +
      (if p then (1:ℂ) else -1) *
        ⟪(D.read w:H),M.matrix (originalWordHeatTime851 n) (Q (D.read w))⟫_ℂ -
      ⟪(D.read w:H),N.matrix (originalWordHeatTime851 n) (D.read w)⟫_ℂ) _ _
    simp only [hq,hb]
    exact h w
  intro x y
  have ht : originalU06Origin851 M (B x) y +
      (if p then (1:ℂ) else -1) * originalU06Origin851 M x (Q y) =
      originalU06Origin851 N x y := he.eq x y
  cases p <;> simpa [sub_eq_add_neg] using ht

#print axioms XuGap.SelectedSector.FirstWard
#print axioms XuGap.SelectedSector.AtOrigin
#print axioms XuGap.SelectedSector.FirstWard.origin
end XuGap.SelectedSector
