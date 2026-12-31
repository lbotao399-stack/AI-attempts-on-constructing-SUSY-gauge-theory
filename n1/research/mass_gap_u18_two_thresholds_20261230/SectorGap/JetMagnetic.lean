import SectorGap.JetLowData
import SectorGap.JetProgramme

/-!
# The magnetic box under the very same change of representatives

Keep the original box, bare coupling, profiles and scalar. In
particular the subtracted mean is still computed in A, even for a
pair inserted on P. The new selections require their own limit map.
-/

noncomputable section
open GoT LatticeGap LatticeGap.Xi LatticeDag
open SectorGap.LocalOrder.Jets
namespace SectorGap.SiteMean

variable {P : Programme} (X : Auxiliary P) (L : Selection (adjust P.R) → Mixture)

def liftAux : Auxiliary (liftProgramme P.R L) where
  d := X.d
  d_pos := X.d_pos
  lattice := X.lattice
  lattice_side := X.lattice_side
  Z := X.Z
  Z_pos := X.Z_pos
  R0 := adjust X.R0
  R0_massless h := congrArg adjust (X.R0_massless h)
  f := X.f
  g := X.g
  f_nonneg := X.f_nonneg
  g_nonneg := X.g_nonneg
  f_int := X.f_int
  g_int := X.g_int
  sep := X.sep

theorem lift_start {n : FieldNodes.Names} {V : Label} (h : Setup X n V) :
    LiftSetup (liftAux X L) P.R n V := by
  refine ⟨h.mass,rfl,?_,h.literal,h.quarter,h.time,h.axial,h.variation⟩
  intro i N
  have e := h.plus i N
  rw [X.R0_massless h.mass] at e
  exact e

theorem magnetic_field (i N : ℕ) {V : Label} (h : Low V) (f : Test) :
    (liftAux X L).field i N V f = X.field i N V f := by
  have a : (liftAux X L).R0.ren i N V = X.R0.ren i N V := low_ren X.R0 i N h
  have b : (liftAux X L).R0.smear i N V f = X.R0.smear i N V f := low_smear X.R0 i N h f
  funext U
  rw [Auxiliary.field,a,b]
  rfl

theorem magnetic_corr (i N : ℕ) (w : Word Label) (h : ∀ p ∈ w, Low p.1) :
    (liftAux X L).corr i N w = X.corr i N w := by
  unfold Auxiliary.corr
  apply congrArg
  funext U
  congr 1
  exact List.map_congr_left fun p hp => congrFun (magnetic_field X L i N (h p hp) p.2) U

theorem magnetic_plus (i N : ℕ) (f : Test) :
    (liftAux X L).plus i N f = X.plus i N f := rfl

theorem magnetic_pair (i N : ℕ) (f g : Test) :
    (liftAux X L).pair i N f g = X.pair i N f g := rfl

theorem magnetic_test (s : ℝ) : MomentTest.Single (liftAux X L) s ↔ MomentTest.Single X s :=
  Iff.rfl

end SectorGap.SiteMean

#print axioms SectorGap.SiteMean.lift_start
#print axioms SectorGap.SiteMean.magnetic_field
#print axioms SectorGap.SiteMean.magnetic_corr
#print axioms SectorGap.SiteMean.magnetic_plus
#print axioms SectorGap.SiteMean.magnetic_pair
#print axioms SectorGap.SiteMean.magnetic_test
