import ChargeLimit.PeriodCompact
import ChargeLimit.GapCovariance

/-! Simultaneous local convergence of measured scalar functions
off the diagonals. No value at a collision is tested. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ChargeLimit.Heat.Period
open VacuumSign
open Gaps
variable {α : ℕ → Type} {n : ℕ} {χ : Fin 3} {i u v : ℕ → ℕ}

abbrev Table (α : ℕ → Type) := ∀ n, α n → Tuple4 n → ℂ

def off (n : ℕ) := {X : Tuple4 n | Function.Injective X}

def collected (F : Table α) : Gaps.Readings := fun n => range (F n)

def Panels (F : ℕ → Table α) := ∀ n (a : α n), CompactTest (fun k => F k n a) (off n)

structure ReadsTable (F : ℕ → Table α) (f : Table α) : Prop where
  regular : Separate (collected f)
  localLimit : ∀ n (a : α n),
    TendstoLocallyUniformlyOn (fun k => F k n a) (f n a) atTop (off n)

variable {F : ℕ → Table α} {f : Table α}

theorem Panels.extract [∀ n, Countable (α n)] (h : Panels F) :
    ∃ i : ℕ → ℕ, StrictMono i ∧ ∃ f, ReadsTable (F ∘ i) f := by
  let I := Σ n, α n
  let g (a : I) (k : ℕ) := F k a.1 a.2
  obtain ⟨i,hi,hu⟩ := Period.extract (X := fun a : I => Tuple4 a.1)
    (s := fun a => off a.1) (F := g) (fun a => h a.1 a.2)
  let f : Table α := fun n a => value (g ⟨n,a⟩ ∘ i)
  refine ⟨i,hi,f,?_,fun n a => (hu ⟨n,a⟩).2⟩
  rintro n _ ⟨a,rfl⟩
  exact (hu ⟨n,a⟩).1

namespace ReadsTable

lemma retain (h : ReadsTable (F ∘ u) f) (hr : Retains u v) : ReadsTable (F ∘ v) f := by
  refine ⟨h.regular,fun n a U hU x hx => ?_⟩
  obtain ⟨V,hV,ht⟩ := h.localLimit n a U hU x hx
  exact ⟨V,hV,hr (fun k => ∀ y ∈ V, (f n a y,F k n a y) ∈ U) ht⟩

lemma further (h : ReadsTable F f) (hi : StrictMono i) : ReadsTable (F ∘ i) f :=
  retain (u := id) (F := F) h (fun _ ht => hi.tendsto_atTop.eventually ht)

lemma point (h : ReadsTable F f) (a : α n) {X : Tuple4 n} (hx : Function.Injective X) :
    Tendsto (fun k => F k n a X) atTop (𝓝 (f n a X)) :=
  (h.localLimit n a).tendsto_at hx

theorem compact (h : ReadsTable F f) (a : α n) {K : Set (Tuple4 n)}
    (hk : IsCompact K) (ho : K ⊆ off n) : TendstoUniformlyOn (fun k => F k n a) (f n a) atTop K :=
  (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hk).mp ((h.localLimit n a).mono ho)

theorem vanishing (h : ReadsTable F f) (hz : DistinctZero (collected f)) (a : α n)
    {K : Set (Tuple4 n)} (hk : IsCompact K) (ho : K ⊆ off n) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ X ∈ K, ‖F k n a X‖ < ε := by
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h.compact a hk ho) _ he] with k ht
  intro X hx
  simpa only [hz n (f n a) (mem_range_self a) X (ho hx),dist_zero_left] using ht X hx

end ReadsTable
end ChargeLimit.Heat.Period
