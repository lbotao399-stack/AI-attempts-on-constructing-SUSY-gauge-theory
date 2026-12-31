import ChargeLimit.HeatConstruction

/-! Check the Ward tests with bounded operators at positive heat.
No field on an unbounded domain is used in these inputs. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat
open Ordered Tubes
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open Physical GNS
variable {K : Flow E} {A : Rows K} {r : ℝ}

variable {V : UnitEnd K} {z y w : ℂ} {B : TestFamily}

def WardPolynomial (z y w : ℂ) (B : TestFamily) (i : B.Insertion) (b : B.Code) : Formal :=
  Ward.equation z y w i.1 i.2.1 i.2.2 (ket (B.decode b))

structure WardLimits (A : Rows K) (V : UnitEnd K) (B : TestFamily) (z y w : ℂ) : Prop where
  nonzero : w ≠ 0
  vacuum : Tendsto (fun n =>
    (⟪V.vec,A.finite V n (Ward.clock z y (ket []))⟫_ℂ).re) atTop (𝓝 0)
  equations : ∀ i b, Tendsto (fun n => A.finite V n (WardPolynomial z y w B i b)) atTop (𝓝 0)

namespace Reflected
variable (ha : Reflected A) (V : UnitEnd K)
include ha

@[simp] theorem empty : A.vector V [] = V.vec :=
  tendsto_nhds_unique (ha.vector_limit V shrinks_uniform []) tendsto_const_nhds

lemma read_sum (P : Formal) :
    readSum (A.data V.ends).moment P = ⟪V.vec,A.prepare V P⟫_ℂ := by
  rw [read_gram,← ha.gram_pair V,Rows.prepare_ket,ha.empty V]

lemma clock_limit (z y : ℂ) :
    Tendsto (fun n => (⟪V.vec,A.finite V n (Ward.clock z y (ket []))⟫_ℂ).re)
      atTop (𝓝 (Ward.vacuumTest (A.data V.ends).moment z y)) := by
  rw [Ward.vacuumTest,ha.read_sum V]
  exact (Complex.continuous_re.tendsto _).comp
    (tendsto_const_nhds.inner (𝕜:=ℂ) (ha.finite_limit V _))

lemma error_iff (P : Formal) :
    GNS.square (A.data V.ends).moment P = 0 ↔
      Tendsto (fun n => A.finite V n P) atTop (𝓝 0) := by
  rw [ha.square_value V,sq_eq_zero_iff,norm_eq_zero]
  exact ⟨fun he => he ▸ ha.finite_limit V P,fun ht => tendsto_nhds_unique (ha.finite_limit V P) ht⟩

theorem ward_iff :
    WardLimits A V B z y w ↔ Ward.Counted B (A.data V.ends).moment z y w := by
  constructor
  · intro h
    exact ⟨h.nonzero,tendsto_nhds_unique (ha.clock_limit V z y) h.vacuum,
      fun i b => (ha.error_iff V _).mpr (h.equations i b)⟩
  intro h
  exact ⟨h.nonzero,h.vacuum ▸ ha.clock_limit V z y,
    fun i b => (ha.error_iff V _).mp (h.equations i b)⟩

end Reflected
end ChargeLimit.Heat
