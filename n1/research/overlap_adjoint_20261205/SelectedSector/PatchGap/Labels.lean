import PatchGap.Order
import PatchGap.Channel

/-! Original positive plaquettes and noise bonds. The direct and transported fine color triples share one parent. Noise has its own three components. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
variable [NeZero n]

variable {H : Type} {m : ℕ}

abbrev Plaquette (n : ℕ) := Site n × {ij : Fin 4 × Fin 4 // ij.1 < ij.2}
abbrev Parent (H : Type) (n m : ℕ) := H × (Plaquette n ⊕ Link m)
abbrev Label (H : Type) (n m : ℕ) :=
  H × ((Plaquette n × Fin 2 × Fin 3) ⊕ (Link m × Fin 3))

def positive (p : CurlRead n) (h : p.2.1 < p.2.2) : Plaquette n := (p.1,⟨p.2,h⟩)
def oriented (p : Plaquette n) : CurlRead n := (p.1,p.2.val)

def parent : Label H n m → Parent H n m
  | (h,.inl (p,_)) => (h,.inl p)
  | (h,.inr (b,_)) => (h,.inr b)

def direct (m : ℕ) (h : H) (p : Plaquette n) : Fin 3 ↪ Label H n m where
  toFun c := (h,.inl (p,0,c))
  inj' := by intro c d e; simpa using e

def transported (m : ℕ) (h : H) (p : Plaquette n) : Fin 3 ↪ Label H n m where
  toFun c := (h,.inl (p,1,c))
  inj' := by intro c d e; simpa using e

def noise (n : ℕ) (h : H) (b : Link m) : Fin 3 ↪ Label H n m where
  toFun c := (h,.inr (b,c))
  inj' := by intro c d e; simpa using e

omit [NeZero n] in
theorem same_parent (h : H) (p : Plaquette n) (i j : Fin 3) :
    parent (direct m h p i) = parent (transported m h p j) := rfl

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.Plaquette
#print axioms XuGap.PatchGap.Parent
#print axioms XuGap.PatchGap.Label
#print axioms XuGap.PatchGap.positive
#print axioms XuGap.PatchGap.oriented
#print axioms XuGap.PatchGap.parent
#print axioms XuGap.PatchGap.direct
#print axioms XuGap.PatchGap.transported
#print axioms XuGap.PatchGap.noise
#print axioms XuGap.PatchGap.same_parent
