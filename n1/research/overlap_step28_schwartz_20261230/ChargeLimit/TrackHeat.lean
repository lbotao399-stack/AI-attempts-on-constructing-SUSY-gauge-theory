import ChargeLimit.TrackShort
import ChargeLimit.FixedPeriod

/-! Keep the very same signed observations, scales and arrays
for both the heat readings and the interaction test. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat.Mesh
open Ordered Coordinates Tubes
variable {k n : ℕ} {Z : Grid} {σ : ℕ → Stage}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {K : Flow E} {A : Rows K} {V : Ends K}

theorem OrderedCurve.products (h : OrderedCurve Z (A.data V) σ) (hv : V.Fixed)
    {m : ℕ} (hs : (Z.curve (tail σ m)).full.Scaling) :
    AllProducts (Z.curve (tail σ m)).full A V := by
  refine ⟨hs,?_⟩
  intro k j f hf
  obtain ⟨e,he⟩ := hf.2
  refine ⟨e,he,?_⟩
  rw [← (A.clock_integral hv j hf.1 he).2]
  exact (h.tendsto j _ hf.ordered).comp (tendsto_add_atTop_nat m)

structure Signed (Z : Grid) (A : Rows K) (V : Ends K) : Prop where
  scaling : Z.Scaling
  compare : Compared Z (A.data V)
  short : Short Z

structure Selected (Z : Grid) (A : Rows K) (V : Ends K) (σ : ℕ → Stage) : Prop where
  products : ChosenProducts (Z.curve σ).full A V
  short : Free.LatticeShort (Z.curve σ).full

namespace Signed
variable (h : Signed Z A V)
include h

theorem limits : Limits Z (A.data V) nested :=
  h.compare.limits h.scaling (A.localLinear V)

theorem tracked (hv : V.Fixed) :
    Track (fun σ => ∃ m, Selected Z A V (tail σ m)) := by
  have ht := (compared_iff h.scaling (A.localLinear V)).mp h.compare
  refine (ht.both ((valid h.scaling).both h.short.tracked)).mono ?_
  rintro σ ⟨hp,⟨m,hm⟩,hw⟩
  exact ⟨m,(hp.products hv hm).chosen,hw.along (tendsto_add_atTop_nat m)⟩

theorem select (hv : V.Fixed) :
    ∃ σ : ℕ → Stage, StrictMono (Prod.fst ∘ σ) ∧ StrictMono (Prod.snd ∘ σ) ∧
      Selected Z A V σ := by
  obtain ⟨σ,hx,hy,m,hm⟩ := (h.tracked hv).pick
  have ha : StrictMono (fun n : ℕ => n+m) := fun _ _ hu => Nat.add_lt_add_right hu m
  exact ⟨tail σ m,hx.comp ha,hy.comp ha,hm⟩

end Signed

omit [CompleteSpace E] in
theorem two_limits (u : ℕ → Data)
    (h : ∀ k (j : Fin k → Paper.Field) n (p : ↥(chosen k n)),
      ∀ᶠ i in atTop, Tendsto (fun m => (finite Z (i,m)).get j p.val.val.val)
        atTop (𝓝 ((u i).get j p.val.val.val)))
    (e : ∀ k (j : Fin k → Paper.Field) n (p : ↥(chosen k n)),
      Tendsto (fun i => (u i).get j p.val.val.val) atTop (𝓝 ((A.data V).get j p.val.val.val))) :
    Probes Z (A.data V) nested :=
  fun k j n p => nested_of_limits _ (h k j n p) (e k j n p)

end ChargeLimit.Heat.Mesh
