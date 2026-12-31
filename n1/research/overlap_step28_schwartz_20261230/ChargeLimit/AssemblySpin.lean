import ChargeLimit.PeriodCommon
import ChargeLimit.BridgeRays

/-! The chirality checks can be performed on the same
unextracted Gram entries used for the positive shifts. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat.Assembly
open GNS Physical Ordered Coordinates Reconstruction
variable {D : Type} [AddCommGroup D] [Module ℂ D] {α : ℕ → Type}
open Period
variable {P : Setup D} {V : Series D α} {G : Entries D} {f : Period.Table α} {E : ℕ → ℝ}

def Diagonal (P : Setup D) (M : ℕ → Entries D) (F H : Module.End ℂ D) :=
  ∀ k, Tendsto (fun n => M n (H (P.probes k)) (P.S 1 0 (F (P.probes k)))) atTop (𝓝 0)

def Spin (P : Setup D) (M : ℕ → Entries D) :=
  (∀ i, Diagonal P M (P.q.left i) (P.q.right i)) ∧
    Diagonal P M (P.q.left 0 + P.q.left 1) (P.q.right 0 + P.q.right 1)

variable {M : ℕ → Entries D}

lemma diagonal_iff (a : ReadsGram M G) {F H : Module.End ℂ D} :
    Diagonal P M F H ↔ Bridge.Diagonal G P.S P.probes F H := by
  constructor
  · intro h k
    exact tendsto_nhds_unique (a _ _) (h k)
  intro h k
  have ht := a (H (P.probes k)) (P.S 1 0 (F (P.probes k)))
  rwa [h k] at ht

theorem spin_iff (a : ReadsGram M G) :
    Spin P M ↔ Bridge.SpinList G P.S P.probes P.q :=
  and_congr (forall_congr' fun _ => diagonal_iff a) (diagonal_iff a)

theorem pure_iff (a : Result P V E G f) :
    Spin P (entries V) ↔ Gaps.NoChiralFlux G P.q :=
  (spin_iff a.form).trans (Bridge.spin_iff a.calculus a.laws.reflected a.total)

theorem component_iff (a : Result P V E G f) (d : Gaps.SpinTurn G P.q) :
    Diagonal P (entries V) (P.q.left 0) (P.q.right 0) ↔ Gaps.NoChiralFlux G P.q :=
  (diagonal_iff a.form).trans (Bridge.single_ray_iff a.calculus a.laws.reflected a.total d)

end ChargeLimit.Heat.Assembly
