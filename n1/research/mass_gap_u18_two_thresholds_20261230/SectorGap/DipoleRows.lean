import SectorGap.DipoleSpin
import SectorGap.DipoleVector

/-!
# A finite table of label defects with two common coefficients

The vector and spinor indices use the conventions of GoT.Theory.
Keep the trace term, both improvements and the complex coefficient of
the variation of R. The stress coefficient is real. No regulator
value of either coefficient has been prescribed.
-/

noncomputable section
open GoT GoT.Theory LatticeGap LatticeDag LatticeDag.FieldNodes
namespace SectorGap.Dipole

abbrev Fixed := Probe ⊕ Fin 3 ⊕ (Fin 3 × PairIndex) ⊕ Fin 2
abbrev Trace := Index ⊕ Index
abbrev Stress := Fin 2 × Fin 4 × Fin 2

variable (o : Ops) (n : Names)

def axialLabel (i : PairIndex) : Label := ∑ μ, tm μ i.1 i.2 • n.R μ

def axialError (j : Fin 3 × PairIndex) : Label :=
  o.rot (planes j.1) (axialLabel n j.2) - ∑ k, axialMat (planes j.1) j.2 k • axialLabel n k

def fixed : Fixed → Label :=
  Sum.elim (defect o n) (Sum.elim (fun j => o.rot (planes j) n.φ - n.φ)
    (Sum.elim (axialError o n) (fun α => n.δb α n.φ)))

def traceTarget : Trace → Label :=
  Sum.elim
    (fun (α,β,β') => current n (β,β',α) - n.δ α (axialLabel n (β,β')))
    (fun (α,β,β') => current n (β,β',α) - current n (α,β',β))

def traceColumn : Trace → Label :=
  Sum.elim
    (fun (α,β,β') => (4 / 3 * eps α β) • n.δb β' n.φb)
    (fun (α,β,β') => (2 * eps α β) • n.δb β' n.φb)

def improve1 (μ ν : Fin 4) : Label :=
  o.der ν (n.R μ) - if μ = ν then ∑ j, o.der j (n.R j) else 0

def improve3 (μ ν : Fin 4) : Label :=
  ∑ ρ, ∑ σ, lc μ ν ρ σ • o.der ρ (n.R σ)

def stressTarget : Stress → Label :=
  fun (α',μ,α) => n.δb α' (n.J μ α)

def stressColumn : Stress → Label :=
  fun (α',μ,α) => ∑ ν, tm ν α α' •
    (n.Θ μ ν + (1 / 2 : ℂ) • improve1 o n μ ν + (1 / 4 : ℂ) • improve3 o n μ ν)

def fits (M : Mixture) : Prop :=
  (∀ i, M.read (fixed o n i) = 0) ∧
  (∃ a : ℝ, ∀ i, M.read (stressTarget n i) = (a : ℂ) • M.read (stressColumn o n i)) ∧
  (∃ r : ℂ, ∀ i, M.read (traceTarget n i) = r • M.read (traceColumn n i))

theorem counts : Fintype.card Fixed = 41 ∧ Fintype.card Stress = 16 ∧ Fintype.card Trace = 16 := by
  simp [Fixed,Stress,Trace,Probe,Index,PairIndex]

end SectorGap.Dipole

#print axioms SectorGap.Dipole.counts
