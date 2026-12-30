import ChVSchwartz

/-!
# Both exchange orders follow from the spin sign and weak adjointness
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace ChiralValues
variable {T : Theory}

theorem sign (d : ChargeLift.Data T) (r : Spin T) (a : Fin 2) :
    twist T (T.Qb a) = -T.Qb a := by
  have l : lo T (-1) * T.Q a = -(T.Q a * lo T (-1)) :=
    LinearMap.ext fun v => Subtype.ext (r a v)
  have f : IsAdj (T.Qb a) (-T.Q a) := by
    intro v w
    rw [d.star,LinearMap.neg_apply,Submodule.coe_neg,inner_neg_left]
  have k := twist_adj f
  have j : twist T (-T.Q a) = T.Q a := by
    have q : lo T (-1) * -T.Q a = -(lo T (-1) * T.Q a) := by
      apply LinearMap.ext
      intro x
      simp only [Module.End.mul_apply,LinearMap.neg_apply,map_neg]
    rw [twist,q,l,neg_neg,mul_assoc,square,mul_one]
  rw [j] at k
  apply LinearMap.ext
  intro v
  apply Move.ext_weak
  intro w
  rw [k v w,LinearMap.neg_apply,Submodule.coe_neg,inner_neg_right,d.star,neg_neg]

def Exchange (T : Theory) (V : T.L) (h : Test) : Prop :=
  ∀ a, T.field V h * T.Qb a = T.Qb a * T.field (T.par V) h

theorem commute (d : ChargeLift.Data T) (b : SectorValue.EnergyBound T)
    {V : T.L} (c : Chiral T V) (h : Test) (a : Fin 2) :
    T.Qb a * T.field V h = T.field (T.par V) h * T.Qb a := by
  have e := schwartz d b a V h
  rw [c,map_zero,LinearMap.zero_apply] at e
  exact sub_eq_zero.mp e

theorem exchange (g : Graded T) (d : ChargeLift.Data T) (b : SectorValue.EnergyBound T)
    (r : Spin T) {V : T.L} (c : Chiral T V) (h : Test) : Exchange T V h := by
  intro a
  have q := congrArg (twist T) (commute d b c h a)
  rw [twist_mul,twist_mul,twist_field g,twist_field g,sign d r,par_par] at q
  apply LinearMap.ext
  intro x
  have u := congrArg (fun A : Module.End ℂ T.U.smooth => A x) q
  simp only [Module.End.mul_apply,LinearMap.neg_apply,map_neg,neg_inj] at u
  exact u.symm

theorem exchange_parity (d : ChargeLift.Data T) (b : SectorValue.EnergyBound T)
    {V : T.L} (c : Chiral T (T.par V)) (h : Test) : Exchange T V h := by
  intro a
  simpa only [par_par] using (commute d b c h a).symm

#print axioms ChiralValues.sign
#print axioms ChiralValues.Exchange
#print axioms ChiralValues.commute
#print axioms ChiralValues.exchange
#print axioms ChiralValues.exchange_parity
end ChiralValues
