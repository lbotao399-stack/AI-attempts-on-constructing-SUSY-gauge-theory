import ChargeLimit.WardLift
import ChargeLimit.AssemblyTarget

/-! Apply the reduction to the existing bounded heat insertions.
All assumptions are imposed on scalar or heat data. -/
noncomputable section
open Paper Filter Set MeasureTheory
open scoped SchwartzMap Topology ContDiff InnerProductSpace
namespace ChargeLimit.LatticeWard
open Ordered GNS Heat Physical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {K : Heat.Flow E} {A : Rows K} {V : UnitEnd K} {B : TestFamily}
variable {L : Regulators} {z y w : ℂ} {C : ℕ → Coefficients}
open Reconstruction Coordinates

structure Match (L : Regulators) (A : Rows K) (V : UnitEnd K) : Prop where
  bounded : BoundedLimit L
  agrees : L.table.moment = (A.data V.ends).moment

theorem heat_match (ha : Reflected A) (hn : shrink L = L) (hr : Charts A V)
    (hp : ChosenProducts L A V.ends) : Match L A V := by
  have h := (chosen_products_iff V.strong).mp hp
  obtain ⟨hc,hd⟩ := all_products_iff.mp h
  exact ⟨hd.bounded hc ha hn (h.charts_iff.mp hr),hd.moments hc.localLinear⟩

def EmptyTest (A : Rows K) (V : UnitEnd K) (B : TestFamily) (z y w : ℂ)
    (i : B.Insertion) :=
  Tendsto (fun n => A.finite V n (WardPolynomial z y w B i [])) atTop (𝓝 0)

lemma empty_iff (ha : Reflected A) (h : Match L A V) (z y w : ℂ)
    (i : B.Insertion) :
    EmptyTest A V B z y w i ↔ ∀ b, Tendsto (fun n =>
      A.finite V n (WardPolynomial z y w B i b)) atTop (𝓝 0) := by
  refine ⟨?_,fun h => h []⟩
  intro ht b
  have hv := (ha.error_iff V _).mpr ht
  apply (ha.error_iff V _).mp
  rw [← h.agrees] at hv ⊢
  exact lift_residual h.bounded (supported.compact (B.inside i.1 i.2.1.property))
    (s:=i.2.2) (z:=z) (y:=y) (w:=w) (n:=i.1) hv (B.decode b)

def EmptyTests (A : Rows K) (V : UnitEnd K) (B : TestFamily) (z y w : ℂ) :=
  ∀ i : B.Insertion, EmptyTest A V B z y w i

theorem heat_iff (ha : Reflected A) (h : Match L A V) (z y w : ℂ) :
    WardLimits A V B z y w ↔ w ≠ 0 ∧
      Tendsto (fun n => (⟪V.vec,A.finite V n (Ward.clock z y (ket []))⟫_ℂ).re) atTop (𝓝 0) ∧
      EmptyTests A V B z y w := by
  refine ⟨fun hl => ⟨hl.nonzero,hl.vacuum,fun i => hl.equations i []⟩,?_⟩
  rintro ⟨hn,hv,he⟩
  exact ⟨hn,hv,fun i => (empty_iff ha h z y w i).mp (he i)⟩

end ChargeLimit.LatticeWard
