import ChargeLimit.BridgeProbes
import ChargeLimit.CoreRotation

/-! The chiral criterion uses the same list of Gram
tests and the same unit separation as the single-current
comparison. -/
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

def Diagonal (G : Entries D) (S : ℝ → Three → D → D) (r : ℕ → D)
    (F H : Module.End ℂ D) := ∀ k, G (H (r k)) (S 1 0 (F (r k))) = 0

def SpinList (G : Entries D) (S : ℝ → Three → D → D) (r : ℕ → D) (q : Flux.Action D) :=
  (∀ i, Diagonal G S r (q.left i) (q.right i)) ∧
    Diagonal G S r (q.left 0 + q.left 1) (q.right 0 + q.right 1)

variable (b : Gaps.Calculus G S q χ) (p : Gaps.MatesOn G S q ⊤) {r : ℕ → D}
include b p

theorem diagonal_iff (hr : Total G r) {F H : Module.End ℂ D} (a : Gaps.Expression q F H) :
    Diagonal G S r F H ↔ Gaps.Ray G S F H := by
  let C := b.gram.carrier
  obtain ⟨L,hL,_⟩ := (a.mul a).heated b p C one_pos
  have he (x : D) : ⟪C.eval x,L (C.eval x)⟫_ℂ = G (H x) (S 1 0 (F x)) := by
    rw [hL,b.shifts.action C one_pos,C.form,Module.End.mul_apply,(a.paired b p) 1 one_pos]
  constructor
  · intro h
    refine ⟨1,one_pos,fun x => ?_⟩
    rw [← he]
    exact (hr.dense C).induction_on (p := fun v => ⟪v,L v⟫_ℂ = 0) (C.eval x)
      (isClosed_eq (by fun_prop) continuous_const) (fun k => (he (r k)).trans (h k))
  intro h k
  have hn := (Gaps.ray_iff b.shifts C (a.paired b p)).mp h
  rw [← he,hL,hn,map_zero,inner_zero_right]

theorem spin_iff (hr : Total G r) : SpinList G S r q ↔ Gaps.NoChiralFlux G q := by
  rw [← Gaps.three_rays_iff b p]
  exact and_congr (forall_congr' fun i =>
    diagonal_iff b p hr (Gaps.Expression.charge true i))
    (diagonal_iff b p hr ((Gaps.Expression.charge true 0).add (Gaps.Expression.charge true 1)))

theorem single_ray_iff (hr : Total G r) (hd : Gaps.SpinTurn G q) :
    Diagonal G S r (q.left 0) (q.right 0) ↔ Gaps.NoChiralFlux G q :=
  (diagonal_iff b p hr (Gaps.Expression.charge true 0)).trans (Gaps.one_ray_iff b p hd)

end ChargeLimit.Heat.Bridge
