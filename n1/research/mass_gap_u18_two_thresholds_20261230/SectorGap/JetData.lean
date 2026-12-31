import SectorGap.JetSpin
import SectorGap.JetFamily
import LatticeGap.Fields

/-!
# Explicit polynomial inputs to the original smooth test

All parameters of the finite superposition are arbitrary. In particular
the zero wave and empty sums are allowed, and neither a differential
equation nor a choice of gauge is an input to this construction.
-/

noncomputable section
open XuGap.ActualFiniteSU2OverlapU01
namespace SectorGap.Jet

structure EvenMode where
  side : Bool
  u : Spinor
  v : Spinor
  aux : Spinor
  n : ℕ
  B : ℂ →L[ℝ] Colour

def EvenMode.toPhoton (a : EvenMode) : Photon :=
  if a.side then Photon.left a.u a.v a.aux a.n a.B else Photon.right a.u a.v a.aux a.n a.B

structure OddMode (m : ℕ) where
  side : Bool
  u : Spinor
  v : Spinor
  n : ℕ
  B : Fin m → ℂ →L[ℂ] OddColour

def OddMode.toFermion {m : ℕ} (b : OddMode m) : Fermion m :=
  ⟨momentum b.u b.v,if b.side then inL b.u else inR b.v,b.n,b.B⟩

theorem OddMode.kernel {m : ℕ} (b : OddMode m) : wave b.toFermion.p b.toFermion.s = 0 := by
  simp only [toFermion]
  split
  · exact wave_left b.u b.v
  · exact wave_right b.u b.v

structure Data where
  m : ℕ
  r : ℕ
  l : ℕ
  even : Fin r → EvenMode
  odd : Fin l → OddMode m

namespace Data

def photons (z : Data) := fun i => (z.even i).toPhoton
def fermions (z : Data) := fun i => (z.odd i).toFermion

def fields (z : Data) : LatticeGap.Smooth where
  A := gauge z.photons
  A_smooth := gauge_smooth z.photons
  size := z.m
  ψ := gluino z.fermions
  ψ_smooth := gluino_smooth z.fermions

/-- Radial gauge, the original linear Maxwell equation and the U01
Dirac equation, without any restriction on the input parameters. -/
theorem free (z : Data) : z.fields.Free where
  radial := gauge_radial z.photons
  maxwell := gauge_maxwell z.photons
  dirac k α x := dirac z.fermions (fun i β => gammaSpin i α β)
    (fun j => congrFun (z.odd j).kernel α) k x

end Data
end SectorGap.Jet

#print axioms SectorGap.Jet.OddMode.kernel
#print axioms SectorGap.Jet.Data.free
