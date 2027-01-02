import ExactContacts.JetVariations
import LatticeSymm.Names

/-!
# A single current list for the independent shell tests

The two coefficients in the spinor current and the coefficient
of the plus label are parameters. The provisional variations are
discarded. Both physical actions will be installed from the tests.
-/

noncomputable section
open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open GoT LatticeGap LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.OneMap
open NativeWindow LatticeDag.FieldNodes LatticeDag.Construct LatticeDag.Split LatticeOpen
open LatticeDag.NameList LatticeGap.Xi
namespace ExactContacts
open LatticeDag.Compact GoT.Theory LatticeDag.ChargeWitness MagneticVacuum
open IndexRoot NativeStages

open FieldBasis TotalJets Recon.Quarter

structure Currents where
  c : ℂ
  nonzero : c ≠ 0
  s : ℂ
  t : ℂ
  R : Fin 4 → Label
  R_dim : ∀ μ, R μ ∈ Label.dim 6
  Θ : Fin 4 → Fin 4 → Label

namespace Currents

variable (j : Currents)

def initial : Names :=
  ⟨j.c • plusLabel,0,j.R,0,0,j.Θ,0,0⟩

def base := LatticeSymm.names j.s j.t j.initial

theorem named : ListConditions j.base ∧ QuarterCurrent j.base :=
  LatticeSymm.named_list j.s j.t j.initial ⟨j.c,j.nonzero,rfl⟩
    (Submodule.smul_mem _ _ plusLabel_dim) j.R_dim
    (fun _ _ _ _ => by simp [initial])

variable {P : Programme} {A : Renormalization P.tr}
  (a : Jet.Regular A) (u : testsHalf Jet.old A j.base)

include a u in
theorem actions : ∃ T, supplies A j.base T :=
  (Jet.half a j.named.1).mpr u

def pair := Classical.choose (j.actions a u)

def namedFields := installPair j.base (j.pair a u)

theorem laws : supplies A j.base (j.pair a u) :=
  Classical.choose_spec (j.actions a u)

theorem original : (j.namedFields a u).φ = j.c • plusLabel ∧
    (j.namedFields a u).J = LatticeSymm.current j.s j.t :=
  ⟨rfl,rfl⟩

theorem legal : ListConditions (j.namedFields a u) ∧ QuarterCurrent (j.namedFields a u) :=
  ⟨(j.laws a u).1,LatticeSymm.current_law (s:=j.s) (t:=j.t) rfl⟩

theorem commutes (α : Fin 2) :
    Intertwines ((j.namedFields a u).δ α) ∧ Intertwines ((j.namedFields a u).δb α) :=
  (j.laws a u).2.2 α

theorem measured (G : Euclid P)
    (f : LatticeFacts P G) (ch : Chosen P G) (n : Named P (j.namedFields a u))
    (m : ∀ b : Selection P.R, EnergyZero (P.limit b).T → ChiralAlignment.MeasuredAt j.base b) :
    ChiralAlignment.Input P (j.namedFields a u) :=
  (ChiralAlignment.clover (j.original a u).2 f ch n m).2

end Currents

end ExactContacts
