import ChargeLimit.LaplaceVolume

/-! Global action comparison on the full tree slice above the identity. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Laplace

open Haar (Links law)
open Force (chord)
open TreeHaar (Free fill read)
variable {E : Type} [Fintype E] {N : ℕ+} {r R : ℝ} {F G : Links E}

variable {V : GaugeField N} {U : GaugeField (N*2)} {β : ℝ} {c : SU2 → ℝ}

def action (V : GaugeField N) (F : Links (Free N)) : ℝ := Force.action (fill V F)

theorem action_cont (V : GaugeField N) : Continuous (action V) := by
  have h := (Optimum.continuous_wilson (N:=N)).comp (TreeHaar.section_cont V)
  change Continuous (fun F => 4 * action V F) at h
  simpa only [mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0)] using h.div_const 4

theorem nonneg (V : GaugeField N) (F : Links (Free N)) : 0 ≤ action V F := by
  have he := Optimum.nonnegative (fill V F)
  change 0 ≤ 4 * action V F at he
  linarith

lemma unit (N : ℕ+) : fill (1 : GaugeField N) 1 = 1 := by
  funext e
  rcases TreeHaar.cases_edge e with ⟨p,rfl⟩ | ⟨p,rfl⟩ | ⟨p,rfl⟩
  · exact TreeHaar.branch_fill _ _ _
  · exact TreeHaar.last _ _ _
  · exact TreeHaar.free _ _ _

lemma cold (N : ℕ+) : action (1 : GaugeField N) 1 = 0 := by
  rw [action,unit]
  have he := Optimum.cold N
  rw [Tree.wilson] at he
  linarith

lemma lower (F : Links (Free N)) (e : Free N) : chord (F e)^2 ≤ 128 * action 1 F := by
  have he := Forest.link_le (fill 1 F) (TreeHaar.slot N e)
  rw [TreeHaar.free] at he
  apply he.trans
  have h := Forest.exact_fiber (TreeHaar.fixed 1 F) (TreeHaar.product 1 F)
  rw [Tree.wilson] at h
  unfold action
  linarith

lemma upper_link {F : Links (Free N)} (hr : 0 < r) (h : F ∈ cap 1 r)
    (e : Haar.Edge (N*2)) : chord (fill 1 F e) < r := by
  rcases TreeHaar.cases_edge e with ⟨p,rfl⟩ | ⟨p,rfl⟩ | ⟨p,rfl⟩
  · rwa [TreeHaar.branch_fill,Forest.su.unit]
  · rwa [TreeHaar.last,Pi.one_apply,Forest.su.unit]
  · rw [TreeHaar.free]
    exact (cap_one hr).mp h p

lemma loop_le (h : ∀ e, chord (U e) < r) (p : Force.Face N) :
    chord (Force.loop p U) ≤ 4*r := by
  unfold Force.loop plaquette
  refine (Forest.su.mul _ _).trans ?_
  rw [Forest.su.inv]
  refine (add_le_add (Forest.su.mul _ _) (Forest.su.mul _ _)).trans ?_
  exact (add_le_add (add_le_add (h _).le (h _).le) (add_le_add (h _).le (h _).le)).trans
    (by linarith)

def price (N : ℕ+) : ℝ := (Force.faces N).card * 8

theorem upper {F : Links (Free N)} (hr : 0 < r) (h : F ∈ cap 1 r) :
    action 1 F ≤ price N * r^2 := by
  have he (p : Force.Face N) (_ : p ∈ Force.faces N) : Force.energy (Force.loop p (fill 1 F)) ≤
      8*r^2 := by
    have hb := loop_le (upper_link hr h) p
    nlinarith [Force.energy_eq (Force.loop p (fill 1 F)),Force.chord_nonneg (Force.loop p (fill 1 F))]
  refine (Finset.sum_le_sum he).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,price,mul_assoc]

end ChargeLimit.Laplace
