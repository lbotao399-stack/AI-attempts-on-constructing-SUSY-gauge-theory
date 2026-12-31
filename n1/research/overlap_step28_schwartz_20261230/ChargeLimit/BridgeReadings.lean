import ChargeLimit.BridgeWord
import ChargeLimit.BridgeSeparation
import ChargeLimit.HeatWard

/-! Scalar comparisons of a single finite current on a compact
physical word with one Euclidean variation across a positive gap.
The gap and the common encompassing radius are fixed before
testing against the Euclidean words. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat.Bridge
open Physical Ordered GNS GNS.Realization
variable {T : QuantumTheory} {W : SectorBase T} {z y w : ℂ}
variable {l : Word} {o : Bool} {i : Fin 2} {n : ℕ}
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {G : Entries D} {S : ℝ → Three → D → D} {q : Flux.Action D} {χ : Fin 3}
variable {C : Carrier G} {V : Evolution C S} {A : Rows V.flow} {Ω : UnitEnd V.flow}

def Compare (S : ℝ → Three → D → D) (C : Carrier G) (V : Evolution C S)
    (A : Rows V.flow) (Ω : UnitEnd V.flow) (B : Module.End ℂ D) (u v : Formal) (t : ℝ) :=
  ∀ x, Tendsto (fun m =>
    ⟪C.eval (S t 0 (B x)),A.finite Ω m u⟫_ℂ -
    ⟪C.eval (S t 0 x),A.finite Ω m v⟫_ℂ) atTop (𝓝 0)

def SingleFlux (S : ℝ → Three → D → D) (C : Carrier G) (V : Evolution C S)
    (A : Rows V.flow) (Ω : UnitEnd V.flow) (q : Flux.Action D) (z y : ℂ) :=
  ∀ o i l, CompactWord l → ∃ n, Covers n l ∧ ∃ t, 0 < t ∧
    Compare S C V A Ω (Gaps.variation q (!o) i) (ket l) (response z y o i n l) t

variable (b : Gaps.Calculus G S q χ) (p : Gaps.MatesOn G S q ⊤) (ha : Reflected A)
include b p ha

theorem compare_iff {L B : Module.End ℂ D} (a : Gaps.Expression q L B)
    {t : ℝ} (ht : 0 < t) (u v : Formal) :
    Compare S C V A Ω B u v t ↔ Linked C L (A.prepare Ω u) (A.prepare Ω v) := by
  rw [a.separated b p ht]
  have he (x : D) :=
    ((tendsto_const_nhds (x := C.eval (S t 0 (B x)))).inner (𝕜 := ℂ)
      (ha.finite_limit Ω u)).sub
    ((tendsto_const_nhds (x := C.eval (S t 0 x))).inner (𝕜 := ℂ)
      (ha.finite_limit Ω v))
  exact ⟨fun h x => sub_eq_zero.mp (tendsto_nhds_unique (he x) (h x)),
    fun h x => sub_eq_zero.mpr (h x) ▸ he x⟩

theorem SingleFlux.graph (h : SingleFlux S C V A Ω q z y) (o : Bool) (i : Fin 2)
    (hl : CompactWord l) :
    ∃ n, Covers n l ∧ Linked C (Gaps.variation q o i) (A.prepare Ω (ket l))
      (A.prepare Ω (response z y o i n l)) := by
  obtain ⟨n,hn,t,ht,he⟩ := h o i l hl
  exact ⟨n,hn,(compare_iff b p ha (Gaps.Expression.charge o i) ht _ _).mp he⟩

end ChargeLimit.Heat.Bridge
