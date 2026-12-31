import ChargeLimit.WardLocal
import ChargeLimit.WardHeat

/-! The unit-gap comparison in the assembly needs only the
single action on the two bilinears at spin index zero. -/
noncomputable section
open Paper Filter Set MeasureTheory
open scoped SchwartzMap Topology ContDiff InnerProductSpace
namespace ChargeLimit.LatticeWard
open Ordered GNS Heat Physical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {K : Heat.Flow E} {A : Rows K} {V : UnitEnd K} {B : TestFamily}
variable {L : Regulators} {z y w : ℂ} {C : ℕ → Coefficients}
open Reconstruction Coordinates

def BilinearTest (A : Rows K) (V : UnitEnd K) (B : TestFamily) (z y w : ℂ) :=
  ∀ n (f : ↥(B.atRadius n)) b, EmptyTest A V B z y w ⟨n,f,.single 0 b⟩

lemma empty_link (ha : Reflected A) (h : Match L A V) (z y w : ℂ) (i : B.Insertion) :
    EmptyTest A V B z y w i ↔ EmptyRow (B:=B) L.table z y w i := by
  unfold EmptyRow
  rw [h.agrees]
  exact (ha.error_iff V _).symm

variable {S : Type} [MeasurableSpace S] {P : Measure S} {R : S → QuantumTheory}

theorem bilinear_ae (ha : Reflected A) (h : Match L A V)
    (hw : ∀ᵐ s ∂P, IsWightman (R s))
    (hm : WordMean P (fun s => (sector (R s)).moment) L.table.moment)
    (hb : BilinearTest A V B z y w) :
    ∀ᵐ s ∂P, ∀ n (f : ↥(B.atRadius n)) b,
      Moment.operator n f z y w 1 (.single 0 b) (R s) = 0 := by
  haveI : ∀ n, Countable (↥(B.atRadius n)) := fun n => (B.small n).to_subtype
  refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun f => ae_all_iff.mpr fun b => ?_
  exact (empty_mean (B:=B) hw hm z y w ⟨n,f,.single 0 b⟩).mp
    ((empty_link (B:=B) ha h z y w _).mp (hb n f b))

theorem unit_all (ha : Reflected A) (h : Match L A V)
    (hb : BilinearTest A V B z y w) (hc : OnWords L.table z y)
    (n : ℕ) (f : ↥(B.atRadius n)) (a : Fin 2) (b : Bool) :
    EmptyTest A V B z y w ⟨n,f,.single a b⟩ := by
  obtain ⟨S,_,P,R,_,hw,hm⟩ := aggregate_law h.bounded
  have hv := (vacuum_ae B hw hm z y).mp ((promote B h.bounded z y).mpr hc)
  rw [empty_link ha h,empty_mean hw hm]
  filter_upwards [hw,hv,bilinear_ae ha h hw hm hb] with s W hs he
  exact singles W hs he n f a b

end ChargeLimit.LatticeWard
