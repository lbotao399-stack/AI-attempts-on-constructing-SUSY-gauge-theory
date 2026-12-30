import SectorFourth.Packet

/-! List-level bookkeeping for one choice of four real-time probes. -/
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
variable {M : Mixture}

def extend (g : Site → Test) : Slot → Test
  | .inl i => bar (g i)
  | .inr i => g i

def Packet.mark (p : Packet M) (g : Site → Test) : Marks M.T :=
  fun i => (M.read (p.v (.inr i)), g i)

theorem Packet.tests_of (p : Packet M) (h : M.T.dim 6 = (Label.dim 6).map M.read)
    {g : Site → Test} (hg : ∀ i, HasCompactSupport (g i) ∧ balanced (g i)) :
    tests M.T (p.mark g) := by
  intro i
  refine ⟨?_,hg i⟩
  rw [h]
  exact ⟨_,p.dim i,rfl⟩

theorem map_sites {A : Type} (v : Site → A) (j : Fin 7) : (sites j).map v = rows v j := by
  fin_cases j <;> rfl

def Packet.chain (p : Packet M) (g : Site → Test) (j : Fin 7) (d : Bool) : Block M.T :=
  List.ofFn fun i : Fin (arity j d) =>
    (M.read (select p.v j d i), select (extend g) j d i)

theorem Packet.mapped (p : Packet M) (g : Site → Test) (j : Fin 7) (d : Bool) :
    p.chain g j d = (slots j d).map fun x => (M.read (p.v x),extend g x) := by
  have e := List.map_ofFn (slots j d).get (fun x => (M.read (p.v x),extend g x))
  rw [List.ofFn_get] at e
  exact e.symm

theorem Packet.primary (p : Packet M) (g : Site → Test) (j : Fin 7) :
    p.chain g j false = rows (p.mark g) j := by
  rw [mapped]
  simp only [slots, Bool.false_eq_true, if_false, List.map_map]
  exact map_sites (p.mark g) j

theorem Packet.both (p : Packet M) (g : Site → Test) (j : Fin 7) :
    p.chain g j true = square M.T (rows (p.mark g) j) := by
  rw [mapped, square, dagger, ← map_sites (p.mark g) j]
  simp only [slots, if_true, List.map_append, List.map_map, List.map_reverse]
  have e : (fun x => (M.read (p.v x), extend g x)) ∘ Sum.inl =
      flip M.T ∘ p.mark g := by
    funext i
    simp [Function.comp_apply,flip,mark,extend,p.star i]
  rw [e]
  rfl

#print axioms SectorFourth.extend
#print axioms SectorFourth.Packet.mark
#print axioms SectorFourth.Packet.tests_of
#print axioms SectorFourth.map_sites
#print axioms SectorFourth.Packet.chain
#print axioms SectorFourth.Packet.mapped
#print axioms SectorFourth.Packet.primary
#print axioms SectorFourth.Packet.both

end SectorFourth
end
