import LocalBounds.LineLocal
import LocalBounds.WordAverage

/-!
The local pair space is real linear. Although the underlying fields are
complex linear combinations, scaling the first column by c scales the
second by its conjugate. We take one norm closure inside H × H.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose
open Continuum
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 4500

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {S Λ : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : PointFamily m Λ} {w : Momentum} {r : ℝ}
    {n : ℕ} {M : ℝ} {W : ℕ → Ops D}
local notation "OpH" => H →L[ℂ] H

variable (g : Generators m) (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)

variable {O O' : Set Spacetime} {p p' : Bool} {A B : Ops D}


def Compose.polyPairs (F : PointFamily m Λ) (O : Set Spacetime) : Submodule ℝ (H × H) where
  carrier := {x | ∃ A, LinePoly F g pos O true A ∧ x = vacPair s A}
  zero_mem' := by
    refine ⟨0,.zero _,?_⟩
    rw [vacPair,show (0 : Ops D).dagger = 0 from map_zero Ops.starRead]
    rfl
  add_mem' := by
    rintro _ _ ⟨A,hA,rfl⟩ ⟨B,hB,rfl⟩
    refine ⟨A+B,.add hA hB,?_⟩
    rw [vacPair,vacPair,vacPair,show (A+B).dagger = A.dagger+B.dagger from map_add Ops.starRead A B]
    rfl
  smul_mem' := by
    rintro c _ ⟨A,hA,rfl⟩
    refine ⟨(c:ℂ) • A,.scale _ hA,?_⟩
    rw [vacPair,vacPair,ops_dagger_smul,Complex.conj_ofReal,← Complex.coe_smul]
    rfl

def Compose.pairClosure (F : PointFamily m Λ) (O : Set Spacetime) : Submodule ℝ (H × H) :=
  (polyPairs g pos F O).topologicalClosure

theorem Compose.pair_closed (F : PointFamily m Λ) (O : Set Spacetime) :
    IsClosed (pairClosure g pos F O : Set (H × H)) := isClosed_closure

theorem Compose.closure_pair (loc : F.Local g pos t)
    (ho : IsOpen O) (ho' : IsOpen O') (sep : Apart O O') {x y : H × H}
    (hx : x ∈ pairClosure g pos F O) (hy : y ∈ pairClosure g pos F O') :
    ⟪x.1,y.1⟫_ℂ + ⟪y.2,x.2⟫_ℂ = 0 := by
  let f := fun u v : H × H => ⟪u.1,v.1⟫_ℂ + ⟪v.2,u.2⟫_ℂ
  have ha (u) : IsClosed {v | f u v = 0} :=
    isClosed_eq (by unfold f; fun_prop) continuous_const
  have hb (v) : IsClosed {u | f u v = 0} :=
    isClosed_eq (by unfold f; fun_prop) continuous_const
  refine closure_minimal (s := (polyPairs g pos F O : Set (H × H))) ?_ (hb y) hx
  rintro _ ⟨A,hA,rfl⟩
  refine closure_minimal (s := (polyPairs g pos F O' : Set (H × H))) ?_ (ha (vacPair s A)) hy
  rintro _ ⟨B,hB,rfl⟩
  exact poly_pair g pos loc ho ho' sep hA hB

theorem Compose.real_integral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (N : Submodule ℝ V) (closed : IsClosed (N : Set V))
    {f : ℝ → V} (hi : Integrable f) (h : ∀ t, f t ∈ N) : (∫ t, f t) ∈ N := by
  letI : IsClosed (N : Set V) := closed
  let q : V →L[ℝ] (V ⧸ N) := N.mkQ.mkContinuous 1 fun v => by
    rw [one_mul]
    exact Submodule.Quotient.norm_mk_le N v
  have eq : ∀ t, q (f t) = 0 := fun t => Submodule.Quotient.mk_eq_zero N |>.mpr (h t)
  apply (Submodule.Quotient.mk_eq_zero N).mp
  change q _ = 0
  rw [← q.integral_comp_comm hi]
  simp only [eq,integral_zero]

#print axioms XuGap.Compose.pair_closed
#print axioms XuGap.Compose.closure_pair
#print axioms XuGap.Compose.real_integral
end XuGap
