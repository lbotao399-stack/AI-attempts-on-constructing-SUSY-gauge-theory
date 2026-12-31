import ChargeLimit.TranslationFit
import ChargeLimit.AtInfinity

/-! Exact fitting from small residuals without bounded coefficients.
It matters here that the selected equations also determine the
homogeneous system. No limit pair is assumed for any approximate fit. -/
noncomputable section
open Paper Filter
open scoped Topology
namespace ChargeLimit.Physical.TestFamily
open Cells
variable (B : TestFamily) {T : QuantumTheory} {W : IsWightman T}
  {s : Finset B.Equation}

def data (V : Kinematics T) (s : Finset B.Equation) (x : Fit) : (↥s → ℂ) × ℝ :=
  (fun q => B.errorAt V q.val (x 0) (x 1) (x 2) 1,costTrace V x)

theorem data_continuous (V : Kinematics T) (s : Finset B.Equation) :
    Continuous (B.data V s) :=
  (continuous_pi fun q : ↥s => (B.error_row V q.val).at_one).prodMk (trace_continuous V)

lemma data_zero (V : Kinematics T) (s : Finset B.Equation) (x : Fit) :
    B.data V s x = 0 ↔
      (∀ q ∈ s, B.errorAt V q (x 0) (x 1) (x 2) 1 = 0) ∧ costTrace V x = 0 := by
  simp only [data,Prod.mk_eq_zero,funext_iff,Pi.zero_apply,Subtype.forall]

/-- All applications of determination occur at zero trace. This
includes the normalized direction when fits escape to infinity. -/
def DeterminesAtZero (V : Kinematics T) (s : Finset B.Equation) : Prop :=
  ∀ z y w t, trace V z y = 0 → (
    (∀ q ∈ s, B.errorAt V q z y w t = 0) ↔ ∀ q, B.errorAt V q z y w t = 0)

theorem inactive (W : IsWightman T) (hs : B.DeterminesAtZero (kin W) s) :
    Escape.Inactive (B.data (kin W) s) 0 := by
  intro x u he hx hu a c
  have ht : costTrace (kin W) u = 0 := trace_at_zero (continuous_snd.continuousAt.tendsto.comp he) hx hu
  have hz : ∀ q, B.errorAt (kin W) q (u 0) (u 1) (u 2) 0 = 0 := by
    apply (hs (u 0) (u 1) (u 2) 0 ht).mp
    intro q hq
    exact (B.error_row _ q).at_zero (tendsto_pi_nhds.mp (continuous_fst.continuousAt.tendsto.comp he) ⟨q,hq⟩) hx hu
  exact Prod.ext (funext fun q : ↥s => B.error_mix W a u c 1 q.val ht hz)
    (trace_invisible _ _ _ ht _)

/-- Each row may be tested to arbitrarily small error. A single
triple is used *within* one finite batch at one tolerance. -/
def Approximate (V : Kinematics T) (s : Finset B.Equation) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ x : Fit, ‖B.data V s x‖ < ε

theorem attain (W : IsWightman T) (hs : B.DeterminesAtZero (kin W) s)
    (h : B.Approximate (kin W) s) : ∃ x, B.data (kin W) s x = 0 := by
  have hc : 0 ∈ closure (Set.range (B.data (kin W) s)) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨x,hx⟩ := h ε hε
    exact ⟨_,⟨x,rfl⟩,by rw [dist_zero_left]; exact hx⟩
  obtain ⟨y,hy,ht⟩ := mem_closure_iff_seq_limit.mp hc
  choose x he using hy
  have heq : B.data (kin W) s ∘ x = y := funext he
  rw [← heq] at ht
  exact Escape.attain (B.data_continuous _ _) (B.inactive W hs) ht

abbrev Small := {s : Finset B.Equation // s.card ≤ 6}

instance : Countable B.Small := by
  unfold Small
  infer_instance

theorem approximate_iff (W : IsWightman T) (hi : Interacting T) :
    (∀ s : B.Small, B.Approximate (kin W) s.val) ↔
      ∃ z y w, WardData (kin W) z y w := by
  constructor
  · intro h
    obtain ⟨s,hc,hs⟩ := B.determining_scalar (kin W)
    obtain ⟨x,hx⟩ := B.attain W (fun z y w t _ => hs z y w t) (h ⟨s,hc⟩)
    obtain ⟨hz,ht⟩ := (B.data_zero _ _ _).mp hx
    exact ⟨x 0,x 1,x 2,(B.checks_iff W hi).mpr
      ⟨ht,(B.physical_equations _ _ _ _).mp ((hs _ _ _ 1).mp hz)⟩⟩
  · rintro ⟨z,y,w,h⟩ s ε hε
    obtain ⟨ht,hp⟩ := (B.checks_iff W hi).mp h
    have hz : B.data (kin W) s.val ![z,y,w] = 0 :=
      (B.data_zero _ _ _).mpr ⟨fun q _ => (B.physical_equations _ _ _ _).mpr hp q,ht⟩
    exact ⟨_,by rw [hz,norm_zero]; exact hε⟩

end ChargeLimit.Physical.TestFamily
