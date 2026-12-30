import ChVPieces
import ChVMoment
import ChVHeat

/-!
# Each Euclidean term reduces to the product of its parity components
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
variable {n : ℕ}

theorem gap_nonneg (x : Fin n → E4) (i : Fin n) : 0 ≤ gap x i := by
  unfold gap
  split
  · apply sub_nonneg.mpr
    exact Tuple.monotone_sort (fun i => x i 0) (Fin.mk_le_mk.mpr (Nat.le_succ _))
  · exact le_rfl

theorem term (s : Seed T) (g : Graded T) (d : ChargeLift.Data T) (u : T.a ≠ 0)
    (b : EnergyBound T) (r : Spin T) {E : T.H → T.U.smooth} (p : Projection T E)
    {z : T.L →ₗ[ℂ] (T.H →L[ℂ] T.H)} (q : Values T E z)
    {B : T.U.BorelCalculus} {D : (E4 → ℂ) → Module.End ℂ T.U.smooth} (j : Realizes B D)
    {V : Fin n → T.L} (c : ∀ i, Chiral T (V i)) (x : Fin n → E4)
    {h : Fin n → Test} (t : ∀ i, ∫ y, h i y = 1) (a : Fin n → Bool) (v : T.H) :
    (E (orderedTerm T D V x h a (E v)) : T.H) =
      moment T z (fun i => piece T (a i) (V i)) (E v) := by
  let W := fun i => piece T (a i) (V i)
  let l := List.ofFn fun i => (W (order x i),h (order x i),heat (gap x i))
  have f : ∀ y ∈ l, Admissible T y.1 y.2.1 ∧ BddSymbol y.2.2 := by
    intro y hy
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
    exact ⟨admissible_piece g d b r (c _) _ _,heat_bdd (gap_nonneg x i)⟩
  have k : (l.map fun y => (∫ a, y.2.1 a) * y.2.2 0).prod = 1 := by
    apply List.prod_eq_one
    intro y hy
    obtain ⟨y,m,rfl⟩ := List.mem_map.mp hy
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp m
    simp only [t,heat_origin,one_mul]
  have e := spectral_core s d u p q j l f v
  rw [k,one_smul] at e
  unfold l at e
  rw [List.map_ofFn] at e
  exact e.trans (DFunLike.congr_fun (reorder s g p q W (order x)) _)

#print axioms ChiralValues.gap_nonneg
#print axioms ChiralValues.term
end ChiralValues
