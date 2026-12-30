import SectorFourth.Tests
import SectorFourth.Seven

/-! The two chiral mass operators. Each insertion has three colours and two opposite spatial translations. -/
noncomputable section
namespace SectorFourth
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped ComplexConjugate
variable {k : ℕ}

abbrev Site := Fin 4
abbrev Colour := Fin 3

structure Leg where
  site : Site
  colour : Colour
  moved : Bool
  down : Bool

def plus (i : Site) : Bool := i == 0 || i == 2

def sign (i : Site) : ℂ := if plus i then -1 else 1

abbrev Choices (k : ℕ) := (Fin k → Colour) × (Fin k → Bool)

def spinPair (i : Site) (a : Colour) (m : Bool) : List Leg :=
  [⟨i,a,m,false⟩,⟨i,a,m,true⟩]

def monomial (v : Fin k → Site) (c : Choices k) : List Leg :=
  (List.ofFn (fun j => spinPair (v j) (c.1 j) (c.2 j))).flatten

def prefactor (v : Fin k → Site) (c : Choices k) : ℂ :=
  ∏ j, sign (v j) * (if c.2 j then (-1:ℂ) else 1)

def bilinear (v : Fin k → Site) : Probe Leg (Choices k) :=
  ⟨prefactor v,monomial v⟩

def axis (a b : Leg) : ℂ :=
  if a.moved || b.moved then 0 else
    if a.colour = b.colour ∧ plus a.site ≠ plus b.site ∧ a.down ≠ b.down then
      sign a.site * (if a.down then (-1:ℂ) else 1) /
        ((a.site.val : ℂ) - (b.site.val : ℂ))^3
    else 0

def sites (j : Fin 7) : List Site := rows (fun i : Site => i) j

def labels (j : Fin 7) : Fin (sites j).length → Site := fun i => (sites j)[i]

def samples (j : Fin 7) : Probe Leg (Choices (sites j).length) :=
  bilinear (labels j)

#print axioms SectorFourth.Site
#print axioms SectorFourth.Colour
#print axioms SectorFourth.Leg
#print axioms SectorFourth.plus
#print axioms SectorFourth.sign
#print axioms SectorFourth.Choices
#print axioms SectorFourth.spinPair
#print axioms SectorFourth.monomial
#print axioms SectorFourth.prefactor
#print axioms SectorFourth.bilinear
#print axioms SectorFourth.axis
#print axioms SectorFourth.sites
#print axioms SectorFourth.labels
#print axioms SectorFourth.samples

end SectorFourth
end
