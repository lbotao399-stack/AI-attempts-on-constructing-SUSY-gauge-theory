import ChVRead
import ChVStep

/-!
# Chiral factorization with arbitrary bounded Borel multipliers between insertions
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace ChiralValues
variable {T : Theory}

open SectorValue

theorem ground_read {E : T.H → T.U.smooth} (p : Projection T E) {B : T.U.BorelCalculus}
    {D : (E4 → ℂ) → Module.End ℂ T.U.smooth} (j : Realizes B D)
    {f} (h : BddSymbol f) (v : T.U.smooth) :
    (E (D f v) : T.H) = f 0 • (E v : T.H) := by
  rw [proj_unique p]
  apply ext_inner_left ℂ
  intro w
  rw [inner_smul_right,proj_adj,proj_adj,j _ h,symbol_fixed B h (fixed_proj _)]

def Admissible (T : Theory) (V : T.L) (h : Test) : Prop :=
  Exchange T V h ∧ ∀ u, Closed T u → Closed T (T.field V h u)

theorem spectral_core (s : Seed T) (d : ChargeLift.Data T) (n : T.a ≠ 0)
    {E : T.H → T.U.smooth} (p : Projection T E)
    {z : T.L →ₗ[ℂ] (T.H →L[ℂ] T.H)} (q : Values T E z)
    {B : T.U.BorelCalculus} {D : (E4 → ℂ) → Module.End ℂ T.U.smooth}
    (j : Realizes B D) (l : List (T.L × Test × (E4 → ℂ)))
    (c : ∀ u ∈ l, Admissible T u.1 u.2.1 ∧ BddSymbol u.2.2) (v : T.H) :
    (E (Kernels T D l (E v)) : T.H) =
      (l.map fun a => (∫ x, a.2.1 x) * a.2.2 0).prod • (l.map fun a => z a.1).prod (E v) := by
  suffices Closed T (Kernels T D l (E v)) ∧
      (E (Kernels T D l (E v)) : T.H) =
        (l.map fun a => (∫ x, a.2.1 x) * a.2.2 0).prod •
          (l.map fun a => z a.1).prod (E v) from this.2
  induction l with
  | nil =>
    simp only [Kernels,List.map_nil,List.prod_nil,Module.End.one_apply,
      ContinuousLinearMap.one_apply,one_smul]
    refine ⟨closed_fixed d (p _).1,?_⟩
    rw [proj_unique p,VacuumCorner.self (fixed_proj _)]
  | cons a l ih =>
    obtain ⟨k,m⟩ := ih (fun u hu => c u (List.mem_cons_of_mem _ hu))
    obtain ⟨u,h⟩ := c a (List.mem_cons_self ..)
    have t := closed_read s d j h k
    rw [show Kernels T D (a::l) = T.field a.1 a.2.1 * D a.2.2 * Kernels T D l from rfl]
    simp only [List.map_cons,List.prod_cons,Module.End.mul_apply,ContinuousLinearMap.mul_apply]
    refine ⟨u.2 _ t,?_⟩
    rw [step s d n p q u.1 t,ground_read p j h,m,map_smul,map_smul,
      smul_smul,smul_smul,mul_assoc]

theorem spectral : SpectralClaim := by
  intro T s g d n b r E p z q B D j l c v
  refine spectral_core s d n p q j l ?_ v
  intro u h
  obtain ⟨k,m⟩ := c u h
  exact ⟨⟨exchange g d b r k _,fun _ => closed_field d b k _⟩,m⟩

#print axioms ChiralValues.ground_read
#print axioms ChiralValues.Admissible
#print axioms ChiralValues.spectral_core
#print axioms ChiralValues.spectral
end ChiralValues
