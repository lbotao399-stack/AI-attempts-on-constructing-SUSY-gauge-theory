import LatticeDag.Split.Charges.WardMultiplet
import GoT.Proof.StaticField

/-! Ward profiles from locality and the established parities of the two currents.
This replaces the R-vector hypothesis in the plateau argument of LocalStress. -/

noncomputable section

open Filter Topology Set Function
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Charges LatticeDag.WardLabels LocalStress
namespace MassScalar

variable {T : Theory}

theorem odd_local (gl : Locality T) {f h : Test} (sep : Spacelike f h)
    (V X : T.L) (p : T.par X = -X) : LocalStress.bracket T f h V X = 0 := by
  have pe : T.par (V + T.par V) = V + T.par V := by rw [map_add, parity_twice, add_comm]
  have po : T.par (V - T.par V) = -(V - T.par V) := by rw [map_sub, parity_twice, neg_sub]
  have a := (gl.local_even _ X pe h f (StaticField.spacelike_symm sep)).symm
  have b := gl.local_odd X _ p po f h sep
  rw [map_add, LinearMap.add_apply, mul_add, add_mul] at a
  rw [map_sub, LinearMap.sub_apply, mul_sub, sub_mul] at b
  have c := congrArg₂ (· + ·) a b
  change T.field X f * T.field V h - T.field (T.par V) h * T.field X f = 0
  apply sub_eq_zero.mpr
  refine smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0) ?_
  beta_reduce at c ⊢
  rw [two_smul, two_smul]
  calc
    _ = _ := (show T.field X f * T.field V h + T.field X f * T.field V h =
      (T.field X f * T.field V h + T.field X f * T.field (T.par V) h) +
      (T.field X f * T.field V h - T.field X f * T.field (T.par V) h) by abel)
    _ = _ := c
    _ = _ := by abel

theorem profiles (gl : Locality T) (cs : CurrentSpinT T) (w : OneWard T) : LocalStress.Ward T := by
  intro ρ τ r hp tp m η χ f kt _ ct _ sl n ball e
  obtain ⟨g, _, off, b, act⟩ := w ρ τ r hp tp m η kt ct sl n
  intro V h c d a
  have sep := exterior_product d m sl ball e off b
  have l := odd_local gl sep V _ (cs.par.1 0 a)
  have j := odd_local gl sep V _ (cs.par.2 0 a)
  rw [bracket_sub, sub_eq_zero] at l j
  exact ⟨l.trans (act V h c d a).1, j.trans (act V h c d a).2⟩

end MassScalar

#print axioms MassScalar.odd_local
#print axioms MassScalar.profiles
