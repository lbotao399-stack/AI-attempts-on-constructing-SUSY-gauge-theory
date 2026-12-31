import TargetWindowComparison.Stages
import TargetWindowComparison.TensorNear

/-! Two point-function estimates on fixed compact sets, independent of the width. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

variable {m : ℕ} {s : Scales} {R : ℝ} {a : Chart m} {v u : ℕ → Fin m → V}
    {K L : Config m → ℂ}

def Ordinary (G : Points V) (s : Scales) (a : Chart m) (v : ℕ → Fin m → V)
    (K : Config m → ℂ) : Prop :=
  TendstoUniformlyOn (fun n => a.scaled G s n (v n)) K atTop (Metric.closedBall a.z (1/4))

def doubledScale (o : Ops V) (G : Points V) (s : Scales) (R : ℝ) (a : Chart m)
    (v u : ℕ → Fin m → V) (r : ℕ × ℕ) :=
  (a.twoSides (separation R r.1)).scaled G s r.2 (extended o (v r.2) (u r.2))

def Crossed (o : Ops V) (G : Points V) (s : Scales) (R : ℝ) (a : Chart m)
    (v u : ℕ → Fin m → V) (K L : Config m → ℂ) : Prop :=
  TendstoUniformlyOn (doubledScale o G s R a v u) (tensor K L) stages
    (Metric.closedBall (join a.z a.z) (1/4))

theorem chart_double (h : Layout R (a.profile 0)) (k : ℕ) (o : Ops V) :
    ∃ R', Layout R' ((a.twoSides (separation R k)).profile 0) := by
  have hd := echo_order (o := o) (h.slab (fun _ => (0:V))) (larger R k)
  rw [reflected_word] at hd
  exact of_order hd

def crossedValue (o : Ops V) (G : Points V) (s : Scales) (R : ℝ) (a : Chart m)
    (v u : ℕ → Fin m → V) (p : ℕ) (r : ℕ × ℕ) :=
  (a.twoSides (separation R r.1)).reads G s (fun n => extended o (v n) (u n)) p r.2

theorem Crossed.limit (t : Crossed o G s R a v u K L)
    (e : Away G) (h : Layout R (a.profile 0)) (g : Near a.z K) (b : Near a.z L) (p : ℕ) :
    Tendsto (crossedValue o G s R a v u p) stages
      (𝓝 (conj (sample p a.z K) * sample p a.z L)) := by
  rw [← tensor_sample]
  refine (tested_limit p ?_ (tensor_near g b) t).congr ?_
  · intro r
    obtain ⟨_,H⟩ := chart_double h r.1 o
    exact (a.twoSides _).regular e H s r.2 _
  · intro r
    exact ((a.twoSides _).sample_eq G s (fun n => extended o (v n) (u n)) p r.2).symm

theorem settle_window (e : Away G) (h : ∀ p, Layout R (a.profile p)) (g : Near a.z K)
    (b : Ordinary G s a v K) (q : Crossed o G s R a v v K K) (p : ℕ) :
    Settles o G (fun n => word (v n) (tests s n (a.profile p))) (sample p a.z K) := by
  refine settle_stages (s := s) (R := R) (fun n => ((h p).packed s n).slab _)
    (Chart.close e (h 0) g b p) ?_
  refine (q.limit e (h 0) g g p).congr ?_
  intro r
  dsimp only [echo,gap,crossedValue,Chart.reads,separation]
  rw [scaled_word]

end
end TargetReconstruction.ShortTest
