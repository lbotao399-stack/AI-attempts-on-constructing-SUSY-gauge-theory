import VfpAdjust

/-!
# The annihilator of the zero-integral tests is the constants
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace VacuumTestsFree

open SmoothProfiles LevelReadings
open Function
open LatticeDag.Split
variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}
variable {U V : Label} {m n : ℕ} {w : Window}

variable {x y : E4}

theorem constant : ConstantClaim := by
  intro w F c h x hx y hy
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  obtain ⟨g,cg,sg,m⟩ := has_mass hx
  let b := (∫ z, g z * F z) / (∫ z, g z)
  have eq : ∀ z ∈ inside w, F z - b = 0 := by
    refine Recon.open_unique (open_inside w) (c.sub continuous_const).continuousOn ?_
    intro f cf sf
    let a := (∫ z, g z)
    let d := (∫ z, f z)
    let p : Test := a • f - d • g
    obtain ⟨cp,sp⟩ := adjustment cf cg sf sg a d
    have mp : (∫ z, p z) = 0 := by
      have e := map_sub (SchwartzMap.integralCLM ℂ (volume : Measure E4) (V := ℂ))
        (a • f) (d • g)
      rw [map_smul,map_smul] at e
      exact e.trans (sub_eq_zero.mpr (mul_comm a d))
    have z := h ⟨p,cp,mp,sp⟩
    have lf : Integrable fun z => f z * F z :=
      (f.continuous.mul c).integrable_of_hasCompactSupport cf.mul_right
    have lg : Integrable fun z => g z * F z :=
      (g.continuous.mul c).integrable_of_hasCompactSupport cg.mul_right
    change (∫ z, p z * F z) = 0 at z
    simp only [p,SchwartzMap.sub_apply,SchwartzMap.smul_apply,smul_eq_mul,sub_mul,
      mul_assoc,integral_sub (lf.const_mul a) (lg.const_mul d),integral_const_mul] at z
    simp only [mul_sub,integral_sub lf ((f.continuous.integrable_of_hasCompactSupport cf).mul_const b),
      integral_mul_const]
    change _ - d * b = 0
    unfold b
    rw [← mul_div_assoc,sub_eq_zero,eq_div_iff m,mul_comm]
    exact sub_eq_zero.mp z
  exact (sub_eq_zero.mp (eq _ hx)).trans (sub_eq_zero.mp (eq _ hy)).symm

#print axioms VacuumTestsFree.constant
end VacuumTestsFree
