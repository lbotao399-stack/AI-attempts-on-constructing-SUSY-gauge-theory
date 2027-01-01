import NativeFlow.Transport
import NativeFlow.Terminal

/-! Keep the level-q fit separate from the route ending at the lattice cutoff. The raw fit uses a start t that is allowed to precede N. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open VisibleFlow
namespace NativeFlow

variable {tr : Trajectory} {s t i N r q : ℕ}
variable {w : Width} {d : ℕ}

structure History (tr : Trajectory) (w : Width) (d r q t N : ℕ) where
  initial : Start d
  terminal : Terminal
  before : List (Layer Field d)
  after : List (Layer Field d)
  lower : Track tr w r q before
  upper : Track tr w q N after
  begins : q ≤ t
  ends : t ≤ N

variable (H : History tr w d r q t N)

def History.fit : Label →ₗ[ℂ] Rows Field Unit d :=
  (asRows d).toLinearMap.comp (H.initial.e d)

def History.reference : Label →ₗ[ℂ] Rows Field Unit d :=
  (atReference H.before (mesh tr r) Unit).comp H.fit

def History.pass : Label →ₗ[ℂ] Rows Field Unit d :=
  (flowing (H.before ++ H.after) Unit).comp H.reference

def volume {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (a b : ℂ) (f : X →ₗ[ℂ] Y) : X →ₗ[ℂ] Y :=
  (a ^ 4)⁻¹ • (b ^ 4 • f)

def History.native : Label →ₗ[ℂ] Native :=
  (out tr w N H.terminal d).comp
    (volume (mesh tr N) (mesh tr r) H.pass)

theorem History.coordinates (v : Label) :
    H.reference v = (mesh tr q ^ 4)⁻¹ • path Unit H.before (H.fit v) :=
  H.lower.reference _

theorem History.cancel (v : Label) :
    mesh tr r ^ 4 • H.pass v = flowing H.after Unit (H.fit v) :=
  same_start H.before H.after (mesh_ne tr r) _

theorem History.value (v : Label) :
    H.native v = out tr w N H.terminal d
      ((mesh tr q ^ 4)⁻¹ • (path Unit H.after).symm (H.fit v)) := by
  rw [History.native,LinearMap.comp_apply]
  change out tr w N H.terminal d ((mesh tr N ^ 4)⁻¹ • (mesh tr r ^ 4 • H.pass v)) = _
  rw [H.cancel,H.upper.output]

theorem History.only_after {r' t' : ℕ} (K : History tr w d r' q t' N)
    (e : H.fit = K.fit) (a : H.after = K.after) (f : H.terminal = K.terminal) :
    H.native = K.native := by
  apply LinearMap.ext
  intro v
  rw [H.value,K.value,e,a,f]

end NativeFlow

#print axioms NativeFlow.History.coordinates
#print axioms NativeFlow.History.cancel
#print axioms NativeFlow.History.value
#print axioms NativeFlow.History.only_after
