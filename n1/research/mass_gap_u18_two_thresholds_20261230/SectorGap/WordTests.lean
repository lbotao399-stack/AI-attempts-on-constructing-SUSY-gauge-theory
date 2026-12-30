import SectorGap.WordResidual
import LatticeDag.Split.Ring.FreeModel
import LatticeDag.Split.Charges.WardLabels
import LatticeDag.Xi

/-!
# Two geometries at the same period and cutoff

The statements up to Joint use no chosen limit theory, point kernels,
derivatives of labels, or unidentified null labels. The dimension is
fixed by the explicit free model. The derivative acts on a test
function on both sides of the comparison.
-/

noncomputable section
namespace SectorGap.Handoff
open Filter Topology GoT LatticeGap LatticeGap.Xi LatticeDag LatticeDag.Xi
open LatticeDag.RingSplit.FreeModel

structure Front where
  f : Test
  l : Word Label
  valid : SepA (f :: tests l)

structure Slot (b : ℝ) where
  left : Word Label
  right : Word Label
  f : Test
  valid : SepP b (tests (left ++ ((0 : Label),f) :: right))

def Front.diff (g : Front) (μ : Fin 4) : Front :=
  ⟨partialT μ g.f, g.l, WardLabels.sep_partial μ g.valid⟩

def Slot.diff {b : ℝ} (p : Slot b) (μ : Fin 4) : Slot b :=
  ⟨p.left,p.right,partialT μ p.f,sepP_shrink (tsupport_partialT μ p.f) p.valid⟩

abbrev Table (n : ℕ) := Panel (Label.dim n) Front (dimF n)
abbrev Entries (n : ℕ) := Checks (Label.dim n) (dimF n)

variable {P : Programme} (X : Auxiliary P) (s : Selection P.R)

def large (a : stage) (g : Front) (V : Label) : ℂ :=
  corr0 X (s.p a.1) (s.c a.2) ((V,g.f) :: g.l)

def small (a : stage) (p : Slot X.d) (V : Label) : ℂ :=
  X.corr (s.p a.1) (s.c a.2) (p.left ++ (V,p.f) :: p.right)

variable {n : ℕ} (T : Table n) (U : Table (n+2))

def Calibrated : Prop :=
  ∀ i j, Tendsto (fun a => large X s a (T.probe i) (T.x j)) tails
    (𝓝 (if i = j then 1 else 0))

def readings (p : Slot X.d) (a : stage) : Entries n → ℂ :=
  residual T U (fun g x => large X s a g x)
    (fun μ g x => large X s a (g.diff μ) x)
    (fun x => small X s a p x) (fun μ x => small X s a (p.diff μ) x)
    (fun x => small X s a p x)

/-- The same tables for every slot and every error tolerance. -/
def Joint : Prop :=
  ∀ z : Selection P.R, ∃ t : ∀ n, Table n, (∀ n, Calibrated X z (t n)) ∧
    ∀ n p, Meets (readings X z (t n) (t (n+2)) p)

/-- A version in which the supplier does not have to find any tables. -/
def Universal : Prop :=
  ∀ (z : Selection P.R) (n : ℕ) (t : Table n) (u : Table (n+2)),
    Calibrated X z t → Calibrated X z u →
    ∀ p, Meets (readings X z t u p)

end SectorGap.Handoff
