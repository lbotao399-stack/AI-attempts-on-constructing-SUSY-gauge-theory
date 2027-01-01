import ChargeLimit.HaarJac

/-! A closed product neighborhood with a strictly positive inverse Jacobian and both chart identities. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.LocalHaar

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Tree (Vec Mat)
open Chart (link)
open Chart.Coordinates (log ambient)
variable {x y : Links E} {u v : Space E} {a b d : ℝ}

structure Regular (E : Type) [Fintype E] where
  a : ℝ
  pos : 0 < a
  read : ∀ u ∈ closedBall (0:Space E) a, get (put u) = u
  move : ∀ x ∈ closedBall (1:Links E) a, ∀ u ∈ closedBall (0:Space E) a,
    x * put (shift x u) = put u
  transport : ∀ x ∈ closedBall (1:Links E) a, ∀ u ∈ closedBall (0:Space E) a,
    DifferentiableAt ℝ (shift x) u ∧ ContinuousAt (Function.uncurry shift) (x,u) ∧
    ContinuousAt (Function.uncurry jac) (x,u) ∧ 0 < jac x u

lemma joint {X Y : Type} [PseudoMetricSpace X] [PseudoMetricSpace Y] {x : X} {y : Y}
    {P : X × Y → Prop} (h : ∀ᶠ z in 𝓝 (x,y), P z) :
    ∃ a : ℝ, 0 < a ∧ ∀ g ∈ closedBall x a, ∀ u ∈ closedBall y a, P (g,u) := by
  obtain ⟨a,ha,he⟩ := nhds_basis_closedBall.mem_iff.mp h
  refine ⟨a,ha,fun g hg u hu => he ?_⟩
  exact mem_closedBall.mpr (max_le (mem_closedBall.mp hg) (mem_closedBall.mp hu))

lemma regular (E : Type) [Fintype E] : Nonempty (Regular E) := by
  let p : Links E × Space E := (1,0)
  have h0 : ContinuousAt (Function.uncurry jac) p := (good E).self_of_nhds.2.2
  have hp : 0 < Function.uncurry jac p := by simp [p,Function.uncurry,jac_one]
  have ht : Tendsto (fun q : Links E × Space E => q.1⁻¹ * put q.2) (𝓝 p) (𝓝 1) := by
    have hd : Continuous (fun q : Links E × Space E => q.1⁻¹ * put q.2) :=
      continuous_fst.inv.mul ((put_cont E).comp continuous_snd)
    simpa [p] using hd.tendsto p
  have hl := (continuous_snd.tendsto p).eventually (left E)
  obtain ⟨a,ha,h⟩ := joint ((good E).and
    ((h0.eventually (lt_mem_nhds hp)).and (hl.and (ht.eventually (right E)))))
  refine ⟨⟨a,ha,fun u hu => (h 1 (mem_closedBall_self ha.le) u hu).2.2.1,?_,?_⟩⟩
  · intro x hx u hu
    rw [shift,(h x hx u hu).2.2.2,mul_inv_cancel_left]
  · intro x hx u hu
    obtain ⟨⟨hd,hc,hj⟩,he,_⟩ := h x hx u hu
    exact ⟨hd,hc,hj,he⟩

end ChargeLimit.LocalHaar
