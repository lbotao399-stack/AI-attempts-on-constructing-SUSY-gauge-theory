import TargetThinRows.Vacuum

/-! A single ladder and finite list of bare arrays at a given cutoff. They do not depend on the separating experiment. -/

namespace TargetThinRows
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume TargetThinNull TargetThinRank Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
    {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
    {m n ν h : ℕ} {φ ψ : ℕ → ℕ}

structure Tower (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (ν : ℕ) where
  space : ℕ → Type
  [group : ∀ i, NormedAddCommGroup (space i)]
  [normed : ∀ i, NormedSpace ℂ (space i)]
  chain : Chain E space
  g : chain.Columns
  last : ℕ
  rows : Fin ν → space (last+1)
  budget : ∀ j, chain.price (last+1) (rows j) ≤ g.C last

attribute [instance] Tower.group Tower.normed

namespace Tower
variable (S : Tower E ν)

def ground (j : Fin ν) := S.chain.read (S.last+1) (S.rows j)
def upper (j : Fin ν) := S.chain.effective (S.last+1) (S.rows j)
def lift := S.chain.ascend (S.last+1)
def ratio := S.g.L S.last
def mesh := S.g.y (S.last+1)

theorem approx (j : Fin ν) :
    ‖S.ground j - S.upper j‖ ≤ S.ratio ^ (-(9:ℝ)/10) :=
  S.g.schedule.close S.last (S.rows j) (S.budget j)

theorem price (j : Fin ν) :
    S.chain.price (S.last+1) (S.rows j) ≤ S.g.schedule.C ((S.last+1)-1) :=
  S.budget j

end Tower

end
end TargetThinRows

#print axioms TargetThinRows.Tower
#print axioms TargetThinRows.Tower.ground
#print axioms TargetThinRows.Tower.upper
#print axioms TargetThinRows.Tower.lift
#print axioms TargetThinRows.Tower.ratio
#print axioms TargetThinRows.Tower.mesh
#print axioms TargetThinRows.Tower.approx
#print axioms TargetThinRows.Tower.price
