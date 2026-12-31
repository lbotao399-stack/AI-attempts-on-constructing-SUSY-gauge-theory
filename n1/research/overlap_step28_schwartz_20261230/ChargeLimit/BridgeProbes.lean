import ChargeLimit.BridgeReadings

/-! One countable dense list of Euclidean tests works at
every fixed positive heat. Both functionals are continuous
in the *ordinary* Gram norm of the test word. -/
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

def Probe (S : ℝ → Three → D → D) (C : Carrier G) (V : Evolution C S)
    (A : Rows V.flow) (Ω : UnitEnd V.flow) (B : Module.End ℂ D) (u v : Formal)
    (t : ℝ) (r : ℕ → D) : Prop :=
  ∀ k, Tendsto (fun m =>
    ⟪C.eval (S t 0 (B (r k))),A.finite Ω m u⟫_ℂ -
    ⟪C.eval (S t 0 (r k)),A.finite Ω m v⟫_ℂ) atTop (𝓝 0)

def Total (G : Entries D) (r : ℕ → D) : Prop :=
  ∀ x, ∀ ε : ℝ, 0 < ε → ∃ k, (G (x - r k) (x - r k)).re < ε^2

lemma Total.dense {r : ℕ → D} (h : Total G r) (C : Carrier G) :
    DenseRange (fun k => C.eval (r k)) := by
  intro z
  refine C.words.total.induction_on z isClosed_closure ?_
  intro x
  exact Metric.mem_closure_iff.mpr fun ε he => by
    obtain ⟨k,hk⟩ := h x ε he
    rw [C.square,map_sub,← dist_eq_norm] at hk
    exact ⟨_,⟨k,rfl⟩,(sq_lt_sq₀ dist_nonneg he.le).mp hk⟩

variable (b : Gaps.Calculus G S q χ) (p : Gaps.MatesOn G S q ⊤) (ha : Reflected A)
include b p ha

theorem probe_iff {L B : Module.End ℂ D} (a : Gaps.Expression q L B)
    {r : ℕ → D} (hr : Total G r) {t : ℝ} (ht : 0 < t) (u v : Formal) :
    Probe S C V A Ω B u v t r ↔ Compare S C V A Ω B u v t := by
  refine ⟨?_,fun h k => h (r k)⟩
  intro h
  rw [compare_iff b p ha a ht,a.separated b p ht]
  obtain ⟨M,hM,_⟩ := a.swap.heated b p C ht
  have he (x : D) : ⟪M (C.eval x),A.prepare Ω u⟫_ℂ =
      ⟪b.shifts.step C t 0 (C.eval x),A.prepare Ω v⟫_ℂ := by
    refine (hr.dense C).induction_on (p := fun z => ⟪M z,A.prepare Ω u⟫_ℂ =
      ⟪b.shifts.step C t 0 z,A.prepare Ω v⟫_ℂ) (C.eval x)
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro k
    rw [hM,b.shifts.action C ht,b.shifts.action C ht]
    exact sub_eq_zero.mp (tendsto_nhds_unique
      (((tendsto_const_nhds (x := C.eval (S t 0 (B (r k))))).inner (𝕜 := ℂ)
        (ha.finite_limit Ω u)).sub ((tendsto_const_nhds (x := C.eval (S t 0 (r k)))).inner
          (𝕜 := ℂ) (ha.finite_limit Ω v))) (h k))
  intro x
  simpa only [hM,b.shifts.action C ht] using he x

end ChargeLimit.Heat.Bridge
