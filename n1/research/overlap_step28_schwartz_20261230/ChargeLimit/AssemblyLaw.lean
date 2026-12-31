import ChargeLimit.TrackCriterion
import ChargeLimit.BridgeCounted

/-! Keep one fixed probability space of actual charged theories
when the cutoff curve is changed. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat.Assembly
open GNS Physical Ordered Coordinates Reconstruction
variable {D : Type} [AddCommGroup D] [Module ℂ D] {α : ℕ → Type}
variable {Z : Grid} {z y w : ℂ} {B : TestFamily} {σ : ℕ → Stage}

structure Ensemble where
  space : Type
  [measurable : MeasurableSpace space]
  μ : Measure space
  T : space → QuantumTheory
  z : ℂ
  y : ℂ
  w : ℂ
  bounds : WordBounds μ (fun s => (sector (T s)).moment)
  fields : ∀ s, (IsWightman (T s) ∧
    (∃ a : Supersymmetry (T s), a.z = z ∧ a.y = y ∧ a.w = w)) ∧ Interacting (T s)

attribute [instance] Ensemble.measurable

namespace Ensemble
variable (A : Ensemble)

def realizes (L : Regulators) := SignedLimits L A.μ (fun s => sector (A.T s))

def along (Z : Grid) (σ : ℕ → Stage) :=
  ∃ m, A.realizes (Z.curve (Mesh.tail σ m)).full

theorem charged {L : Regulators} (h : A.realizes L) :
    ChargedLaw L A.z A.y A.w Interacting :=
  ⟨A.space,A.measurable,A.μ,A.T,h,A.bounds,A.fields⟩

theorem construct (h : A.along Z σ) : Paper.SuperYangMills := by
  obtain ⟨m,hm⟩ := h
  exact (A.charged hm).construct

theorem keep {D : Data} {τ : ℕ → Stage} (h : A.realizes (Z.curve τ).full)
    (href : Mesh.OrderedCurve Z D τ) (ht : Mesh.OrderedCurve Z D σ)
    {m : ℕ} (hs : (Z.curve (Mesh.tail σ m)).full.Scaling) :
    A.realizes (Z.curve (Mesh.tail σ m)).full := by
  refine ⟨hs.cutoff,hs.positive,hs.spacing,hs.period,hs.coupling,hs.parity,h.probability,?_⟩
  intro k j f hf
  obtain ⟨ha,hb⟩ := h.limits j f hf
  refine ⟨ha,?_⟩
  rw [← tendsto_nhds_unique (href.tendsto j f hf) hb]
  exact (ht.tendsto j f hf).comp (tendsto_add_atTop_nat m)

theorem tracked {D : Data} {τ : ℕ → Stage} (h : A.realizes (Z.curve τ).full)
    (href : Mesh.OrderedCurve Z D τ) (hs : Z.Scaling) (hc : Mesh.Compared Z D)
    (hd : LocalLinear D) : Track (A.along Z) := by
  refine (((Mesh.compared_iff hs hd).mp hc).both (Mesh.valid hs)).mono ?_
  rintro σ ⟨ht,m,hm⟩
  exact ⟨m,A.keep h href ht hm⟩

end Ensemble

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {K : Flow E} {A : Rows K} {V : Ends K}

theorem shared (g : Mesh.Signed Z A V) (hv : V.Fixed)
    (h : ∀ σ : ℕ → Stage, Mesh.Selected Z A V σ →
      ChargedLaw (Z.curve σ).full z y w Interacting) :
    ∃ M : Ensemble, M.z = z ∧ M.y = y ∧ M.w = w ∧ Track (M.along Z) := by
  obtain ⟨σ,_,_,hs⟩ := g.select hv
  obtain ⟨S,m,μ,T,hl,hb,ht⟩ := h σ hs
  let M : Ensemble := @Ensemble.mk S m μ T z y w hb ht
  have href : Mesh.OrderedCurve Z (A.data V) σ := by
    obtain ⟨hc,ha⟩ := all_products_iff.mp ((chosen_products_iff hv).mp hs.products)
    intro k j f hf
    rw [← ha.agrees hv hc.localLinear k j f hf]
    exact tendsto_map'_iff.mpr (hc.limit j f hf)
  exact ⟨M,rfl,rfl,rfl,M.tracked hl href g.scaling g.compare (A.localLinear V)⟩

end ChargeLimit.Heat.Assembly
