import SectorGap.DipoleRead
import ChargeSquare.Rotation

/-!
# One scalar for three rotations of the eight current components

The three rotations are the lifted quarter turns in the 32, 10
and 30 planes. A single sum uses the real parts of the reflected
pairs. Its nonnegativity is only needed after taking the limits.
-/

noncomputable section
open scoped Topology InnerProductSpace
open GoT GoT.Theory LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.NameList
open Recon.Quarter
namespace SectorGap.Dipole

abbrev Index := Fin 2 × Fin 2 × Fin 2
abbrev Probe := Fin 3 × Index

def planes : Fin 3 → SL2 × SL2 :=
  ![(exists_lift (show (3 : Fin 4) ≠ 2 by decide)).choose,
    (exists_lift (show (1 : Fin 4) ≠ 0 by decide)).choose,
    (exists_lift (show (3 : Fin 4) ≠ 0 by decide)).choose]

theorem plane_a : IsLift 3 2 (planes 0) :=
  (exists_lift (show (3 : Fin 4) ≠ 2 by decide)).choose_spec

theorem plane_b : IsLift 1 0 (planes 1) :=
  (exists_lift (show (1 : Fin 4) ≠ 0 by decide)).choose_spec

theorem plane_c : IsLift 3 0 (planes 2) :=
  (exists_lift (show (3 : Fin 4) ≠ 0 by decide)).choose_spec

def current (n : Names) (i : Index) : Label := ∑ μ, tm μ i.1 i.2.1 • n.J μ i.2.2

def defect (o : Ops) (n : Names) (p : Probe) : Label :=
  o.rot (planes p.1) (current n p.2) - ∑ j, mat (planes p.1) p.2 j • current n j

def cost (G : Points) (o : Ops) (n : Names) : ℝ := ∑ p, (reading G o (defect o n p)).re

variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}

theorem real_square (B : Built S G o M) (r : ReflectionClauses S G o) (V : Label) :
    ∃ a : ℝ, reading G o V = ((a ^ 2 : ℝ) : ℂ) := by
  obtain ⟨A,h⟩ := vectors B r
  refine ⟨‖A (o.star V) (timePoint 1)‖,?_⟩
  have v := h V (o.star V) (timePoint 1) (by simp [timePoint])
  rw [Complex.ofReal_pow]
  exact v.symm.trans (inner_self_eq_norm_sq_to_K _)

theorem cost_iff (B : Built S G o M) (pt : PointClauses S G o) (rot : RotationClauses G o)
    (r : ReflectionClauses S G o) (tr : TranslationClause G) (n : Names) :
    cost G o n ≤ 0 ↔ ∀ p, M.read (defect o n p) = 0 := by
  have pos (p : Probe) : 0 ≤ (reading G o (defect o n p)).re := by
    obtain ⟨a,h⟩ := real_square B r (defect o n p)
    rw [h,Complex.ofReal_re]; exact sq_nonneg _
  constructor
  · intro h p
    have u := (Finset.single_le_sum (fun k _ => pos k) (Finset.mem_univ p)).trans h
    obtain ⟨a,k⟩ := real_square B r (defect o n p)
    rw [k,Complex.ofReal_re] at u
    rw [← LinearMap.mem_ker,B.ker,← zero_iff B pt rot r tr,k,le_antisymm u (sq_nonneg _),
      Complex.ofReal_zero]
  intro h
  have zero (p) : reading G o (defect o n p) = 0 := by
    rw [zero_iff B pt rot r tr,← B.ker,LinearMap.mem_ker,h]
  simp [cost,zero]

end SectorGap.Dipole

#print axioms SectorGap.Dipole.plane_a
#print axioms SectorGap.Dipole.plane_b
#print axioms SectorGap.Dipole.plane_c
#print axioms SectorGap.Dipole.real_square
#print axioms SectorGap.Dipole.cost_iff
