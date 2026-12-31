import ChargeLimit.PeriodSlope
import ChargeLimit.WordEndpoint

/-! The weak positive shifts and the unit vacuum test need only
be verified by asymptotic checks of Gram entries. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ChargeLimit.Heat.Period
open VacuumSign
open scoped InnerProductSpace
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {G : Entries D} {M : ℕ → Entries D} {r : ℕ → D} {i : ℕ → ℕ}
variable {S : ℝ → Three → D → D} {q : Flux.Action D} {χ : Fin 3}

structure ShiftTest (M : ℕ → Entries D) (S : ℝ → Three → D → D) : Prop where
  reflect : ∀ t, 0 < t → ∀ a x y,
    Tendsto (fun n => M n x (S t a y) - M n (S t (-a) x) y) atTop (𝓝 0)
  sum : ∀ s t, 0 < s → 0 < t → ∀ a b x y,
    Tendsto (fun n => M n x (S (s+t) (a+b) y) - M n x (S s a (S t b y))) atTop (𝓝 0)
  growth : ∀ x, ∀ c : ℝ, 0 < c → ∃ B : ℝ, ∀ t, 0 < t → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, wordNorm (M n) (S t 0 x) < B * Real.exp (c*t) + ε
  origin : ∀ x, Approaches (𝓝[>] (0:ℝ)) (fun n t => (M n x (S t 0 x)).re)
    (fun n => (M n x x).re)

def Normalized (M : ℕ → Entries D) (S : ℝ → Three → D → D) (o : D) :=
  Tendsto (fun n => (M n o o).re) atTop (𝓝 1) ∧
  Tendsto (fun n => (M n o (S 1 0 o)).re) atTop (𝓝 1)

namespace ReadsGram
variable (a : ReadsGram M G)
include a

lemma real (x y : D) : Tendsto (fun n => (M n x y).re) atTop (𝓝 (G x y).re) :=
  Complex.continuous_re.continuousAt.tendsto.comp (a x y)

theorem normalized_iff {o : D} : Normalized M S o ↔ VacuumPair G S o := by
  constructor
  · rintro ⟨hu,hv⟩
    exact ⟨tendsto_nhds_unique (a.real _ _) hu,tendsto_nhds_unique (a.real _ _) hv⟩
  rintro ⟨hu,hv⟩
  have ht := a.real o (S 1 0 o)
  rw [hv] at ht
  exact ⟨hu ▸ a.real _ _,ht⟩

theorem shifts_iff : ShiftTest M S ↔ ShiftLaw G S := by
  have ho (x : D) := approaches_iff (l := 𝓝[>] (0:ℝ))
    (F := fun n t => (M n x (S t 0 x)).re) (f := fun t => (G x (S t 0 x)).re)
    (fun t => a.real _ _) (a.real x x)
  constructor
  · intro h
    refine ⟨fun t ht v x y => (match_iff (a _ _) (a _ _)).mp (h.reflect t ht v x y),
      fun s t hs ht u v x y => (match_iff (a _ _) (a _ _)).mp (h.sum s t hs ht u v x y),
      ?_,fun x => (ho x).mp (h.origin x)⟩
    intro x c hc
    obtain ⟨B,hB⟩ := h.growth x c hc
    exact ⟨B,fun t ht => (upper_iff (a.lengths _)).mp (hB t ht)⟩
  intro h
  refine ⟨fun t ht v x y => (match_iff (a _ _) (a _ _)).mpr (h.reflect t ht v x y),
    fun s t hs ht u v x y => (match_iff (a _ _) (a _ _)).mpr (h.sum s t hs ht u v x y),
    ?_,fun x => (ho x).mpr (h.origin x)⟩
  intro x c hc
  obtain ⟨B,hB⟩ := h.growth x c hc
  exact ⟨B,fun t ht => (upper_iff (a.lengths _)).mpr (hB t ht)⟩

end ReadsGram
end ChargeLimit.Heat.Period
