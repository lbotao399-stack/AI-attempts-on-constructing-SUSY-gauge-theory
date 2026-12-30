import SectorFourth.Bilinear

/-! Free Euclidean spin kernel on four real coordinates, with the normalization π² per insertion. -/
noncomputable section
namespace SectorFourth
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped ComplexConjugate

abbrev Position := Fin 4 → ℝ
abbrev Vertex := Double (Site × Bool)
abbrev Frame := Vertex → Position

def vertex : Double Leg → Vertex
  | .inl a => .inl (a.site,a.moved)
  | .inr a => .inr (a.site,a.moved)

def leg : Double Leg → Leg
  | .inl a | .inr a => a

def chir : Double Leg → Bool
  | .inl a => !plus a.site
  | .inr a => plus a.site

def mass2 (y : Position) : ℝ := (y 0)^2 + (y 1)^2 + (y 2)^2 + (y 3)^2

def timeEntry (p a b : Bool) : ℂ :=
  if a = b then 0 else (if p then -1 else 1) * (if a then -1 else 1)

def spaceEntry (a b : Bool) : ℂ := if a = b then 1 else 0

def numerator (p a b : Bool) (y : Position) : ℂ :=
  timeEntry p a b * y 0 + spaceEntry a b * y 2 +
    Complex.I * (if a = b then (if a then -(y 1) else y 1) else -(y 3) : ℝ)

def free (y : Frame) (a b : Double Leg) : ℂ :=
  if (leg a).colour = (leg b).colour ∧ chir a ≠ chir b then
    let r := y (vertex a) - y (vertex b)
    numerator (chir a) (leg a).down (leg b).down r / (mass2 r : ℂ)^2
  else 0

def plane (u x : ℝ) : Position := ![u,0,x,0]

def entry (c d : ℂ) (u x : ℝ) : ℂ :=
  (c*u + d*x) / ((u:ℂ)^2+(x:ℂ)^2)^2

theorem restrict_plane (p a b : Bool) (u x : ℝ) :
    numerator p a b (plane u x) / (mass2 (plane u x) : ℂ)^2 =
      entry (timeEntry p a b) (spaceEntry a b) u x := by
  have p₀ : plane u x 0 = u := rfl
  have p₁ : plane u x 1 = 0 := rfl
  have p₂ : plane u x 2 = x := rfl
  have p₃ : plane u x 3 = 0 := rfl
  simp [mass2,numerator,p₀,p₁,p₂,p₃,entry]

theorem plane_sub (u v x z : ℝ) : plane u x - plane v z = plane (u-v) (x-z) := by
  funext j
  fin_cases j
  · rfl
  · exact sub_zero (0:ℝ)
  · rfl
  · exact sub_zero (0:ℝ)

#print axioms SectorFourth.Position
#print axioms SectorFourth.Vertex
#print axioms SectorFourth.Frame
#print axioms SectorFourth.vertex
#print axioms SectorFourth.leg
#print axioms SectorFourth.chir
#print axioms SectorFourth.mass2
#print axioms SectorFourth.timeEntry
#print axioms SectorFourth.spaceEntry
#print axioms SectorFourth.numerator
#print axioms SectorFourth.free
#print axioms SectorFourth.plane
#print axioms SectorFourth.entry
#print axioms SectorFourth.restrict_plane
#print axioms SectorFourth.plane_sub

end SectorFourth
end
