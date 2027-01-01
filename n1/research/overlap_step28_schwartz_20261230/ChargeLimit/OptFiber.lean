import ChargeLimit.OptAutomatic
import ChargeLimit.ForceTurn

/-! Existence of global optimizers on the compact nonlinear two-link fiber, without a chart assumption. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Optimum
open Tree (Mat Vec Tangent Links block kinetic effective)
variable {N : ℕ+} {i j : Fin 4} {x : Lattice N} {l : Filter ℝ}

variable {U V : ℝ → GaugeField N} {A B : Links N} {u : ℝ → GaugeField (N*2)} {D : Links (N*2)}

variable {P : GaugeField N} {R S : GaugeField (N*2)} {c : SU2 → ℝ} {β : ℝ}

def fiber (P : GaugeField N) := {R : GaugeField (N*2) | fermionLinks R = P}

lemma inhabited (P : GaugeField N) : (fiber P).Nonempty :=
  ⟨(Haar.coarse N).fill 1 P, by
    change fermionLinks _ = _
    rw [← Haar.coarse_eq,Haar.Chart.read_fill]⟩

lemma compact_fiber (P : GaugeField N) : IsCompact (fiber P) :=
  (isClosed_eq links_continuous continuous_const).isCompact

lemma continuous_wilson : Continuous (Tree.wilson (N:=N)) := by
  unfold Tree.wilson Force.action
  refine continuous_const.mul (continuous_finsetSum _ fun p _ => ?_)
  unfold Force.energy
  exact continuous_const.sub ((Force.trace_cont p).div_const _)

lemma nonnegative (R : GaugeField (N*2)) : 0 ≤ Tree.wilson R := by
  rw [← Forest.actual,Forest.curvatureSq]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma cold (N : ℕ+) : Tree.wilson (N:=N) 1 = 0 := by
  rw [← Forest.actual]
  simp [Forest.curvatureSq,Forest.loop,Forest.su.unit]

lemma trivial (N : ℕ+) : fermionLinks (N:=N) 1 = 1 := by
  funext e
  simp [fermionLinks]

def Minimizes (P : GaugeField N) (R : GaugeField (N*2)) :=
  fermionLinks R = P ∧ ∀ S : GaugeField (N*2), fermionLinks S = P →
    Tree.wilson R ≤ Tree.wilson S

def Maximizes (β : ℝ) (c : SU2 → ℝ) (P : GaugeField N) (R : GaugeField (N*2)) :=
  fermionLinks R = P ∧ ∀ S : GaugeField (N*2), fermionLinks S = P →
    wilsonWeight β c S ≤ wilsonWeight β c R

theorem minimize (P : GaugeField N) : ∃ R, Minimizes P R := by
  obtain ⟨R,h,m⟩ := (compact_fiber P).exists_isMinOn (inhabited P) continuous_wilson.continuousOn
  exact ⟨R,h,fun _ he => m he⟩

theorem maximize (β : ℝ) (hc : IsCutoff c) (P : GaugeField N) :
    ∃ R, Maximizes β c P R := by
  have hw : Continuous (wilsonWeight (N:=N*2) β c) := (wilsonFamily N β hc).continuous
  obtain ⟨R,h,m⟩ := (compact_fiber P).exists_isMaxOn (inhabited P) hw.continuousOn
  exact ⟨R,h,fun _ he => m he⟩

def minimum (P : GaugeField N) := Tree.wilson (minimize P).choose
def maximum (β : ℝ) (hc : IsCutoff c) (P : GaugeField N) :=
  wilsonWeight β c (maximize β hc P).choose

theorem Minimizes.value (h : Minimizes P R) : Tree.wilson R = minimum P :=
  le_antisymm (h.2 _ (minimize P).choose_spec.1) ((minimize P).choose_spec.2 _ h.1)

theorem Maximizes.value (h : Maximizes β c P R) (hc : IsCutoff c) :
    wilsonWeight β c R = maximum β hc P :=
  le_antisymm ((maximize β hc P).choose_spec.2 _ h.1) (h.2 _ (maximize β hc P).choose_spec.1)

end ChargeLimit.Optimum
