import SectorRunning.Selected

/-! Six fixed physical labels in the mixture, with their actual adjoints. -/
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

structure Axes (M : Mixture) where
  V : Six → Label
  dim : ∀ p, V p ∈ Label.dim 6
  real : ∀ p, M.T.star (M.read (V p)) = M.read (V p)

def Axes.fields (A : Axes M) (p : Six) : M.T.L := M.read (A.V p)

theorem Axes.filtered (A : Axes M) (hd : M.T.dim 6 = (Label.dim 6).map M.read) :
    ∀ p, A.fields p ∈ M.T.dim 6 := by
  intro p
  rw [hd]
  exact ⟨_,A.dim p,rfl⟩

def ket (A : Axes M) (d : ℝ) (p q : Six) (i : Fin 4) : Label :=
  mix A.V d p q (phase i)

def bra (A : Axes M) (d : ℝ) (p q : Six) (i : Fin 4) : Label :=
  mix A.V d p q (conj (phase i))

theorem Axes.adjoint (A : Axes M) (d : ℝ) (p q : Six) (i : Fin 4) :
    M.T.star (M.read (bra A d p q i)) = M.read (ket A d p q i) ∧
    M.T.star (M.read (ket A d p q i)) = M.read (bra A d p q i) := by
  simp only [bra,ket,map_mix,adjoint_mix A.real,starRingEnd_self_apply,and_self]

#print axioms SectorRunning.Axes
#print axioms SectorRunning.Axes.fields
#print axioms SectorRunning.Axes.filtered
#print axioms SectorRunning.ket
#print axioms SectorRunning.bra
#print axioms SectorRunning.Axes.adjoint

end SectorRunning
end
