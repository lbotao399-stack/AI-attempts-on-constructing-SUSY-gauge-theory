import SectorFourth.Bumps

/-! One quadruple of lattice labels, all ordered rows and their adjoint reflections. -/
noncomputable section
namespace SectorFourth
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}
variable {P : Programme}

abbrev Slot := Double Site

def slots (j : Fin 7) (d : Bool) : List Slot :=
  if d then (sites j).reverse.map Sum.inl ++ (sites j).map Sum.inr
  else (sites j).map Sum.inr

def arity (j : Fin 7) (d : Bool) := (slots j d).length

def select {A : Type} (v : Slot → A) (j : Fin 7) (d : Bool) : Fin (arity j d) → A :=
  fun i => v ((slots j d).get i)

theorem arity_ne (j : Fin 7) (d : Bool) : arity j d ≠ 0 := by
  fin_cases j <;> cases d <;> decide

def mirror (x : E4) : E4 := EuclideanSpace.single 0 (-2 * x 0) + x

def spatialDifference (f : Test) : Prop :=
  ∃ (g g' : Test) (y : E4), HasCompactSupport g ∧ y 0 = 0 ∧
    (∀ x, g' (x + y) = g x) ∧ f = g - g'

structure Profiles where
  f : Slot → Test
  adjoint : ∀ i x, f (.inl i) x = conj (f (.inr i) (mirror x))
  difference : ∀ i, spatialDifference (f (.inr i))
  ordered : ∀ j d, TimeOrdered (select f j d)

structure Packet (M : Mixture) where
  v : Slot → Label
  profiles : Profiles
  dim : ∀ i, v (.inr i) ∈ Label.dim 6
  star : ∀ i, M.read (v (.inl i)) = M.T.star (M.read (v (.inr i)))

variable {M : Mixture}

def Packet.observe (p : Packet M) (S : Schwinger) : Data :=
  (fun j => S _ (select p.v j false) (select p.profiles.f j false),
    fun j => (S _ (select p.v j true) (select p.profiles.f j true)).re)

def integrals (M : Mixture) : Schwinger :=
  fun k V f => ∫ x : Fin k → E4, M.W k V (euclid x) * ∏ j, f j (x j)

#print axioms SectorFourth.Slot
#print axioms SectorFourth.slots
#print axioms SectorFourth.arity
#print axioms SectorFourth.select
#print axioms SectorFourth.arity_ne
#print axioms SectorFourth.mirror
#print axioms SectorFourth.spatialDifference
#print axioms SectorFourth.Profiles
#print axioms SectorFourth.Packet
#print axioms SectorFourth.Packet.observe
#print axioms SectorFourth.integrals

end SectorFourth
end
