import PhysicalSector.TestRelation
import LatticeDag.FieldNodes

/-! Disintegrate before applying any bound on the number of null fields.
Only continuation and the average of time-ordered products are used. -/
noncomputable section
open Filter MeasureTheory GoT LatticeGap LatticeDag.FieldNodes
open scoped ComplexConjugate
attribute [-instance] SchwartzKernel.instMeasurableSpacePts
namespace PhysicalSector

variable {M : Mixture} {o : Ops} {S : Schwinger} {P : Points}
    {D : Decomposition M.T}
    {G : D.Λ → ∀ k : ℕ, (Fin k → Label) → (Fin k → Fin 4 → ℂ) → ℂ}

def before_rank (M : Mixture) (D : Decomposition M.T)
    (G : D.Λ → ∀ k : ℕ, (Fin k → Label) → (Fin k → Fin 4 → ℂ) → ℂ) : Vacua where
  Λ := D.Λ
  μ := D.μ
  prob := D.prob
  T a := (D.F a).theory
  read _ := M.read
  W := G

def Averages (S : Schwinger) (v : Vacua) : Prop :=
  ∀ k (V : Fin k → Label) (f : Fin k → Test), TimeOrdered f →
    Integrable (fun a => v.corr a V f) v.μ ∧ (∫ a, v.corr a V f ∂v.μ) = S k V f

theorem before_average (b : Built S P o M) (op : Operators M.T) (hd : Decomposes D)
    (cont : SectorContinuation) :
    ∃ G : D.Λ → ∀ k : ℕ, (Fin k → Label) → (Fin k → Fin 4 → ℂ) → ℂ,
      (∀ᵐ a ∂D.μ, ∀ k (V : Fin k → Label),
        Continues (D.F a).theory (fun j => M.read (V j)) (G a k V)) ∧
      Averages S (before_rank M D G) := by
  obtain ⟨W, con, avg⟩ := cont _ b.spaces op D hd
  refine ⟨fun a k V => W a k fun j => M.read (V j), con.mono fun _ t k V => t k _, ?_⟩
  intro k V f hf
  rw [b.euclidean k V f hf]
  exact avg k _ _ (b.continues k V) f hf

theorem smeared_variance (b : Built S P o M) (hd : Decomposes D)
    (hc : ∀ᵐ a ∂D.μ, ∀ k (V : Fin k → Label), Continues (D.F a).theory (fun j => M.read (V j)) (G a k V))
    (avg : Averages S (before_rank M D G)) (V : Fin 2 → Label) {f : Fin 2 → Test}
    (hf : Later f) (c : ℂ) :
    Integrable (fun a => ‖(before_rank M D G).corr a V f - c‖^2) D.μ ∧
    (∫ a, ‖(before_rank M D G).corr a V f - c‖^2 ∂D.μ) ≤
      (S 4 (reflected o.star V) (reflected adjoint f)).re + ‖c‖^2 -
      2 * (S 2 V f * conj c).re := by
  haveI := D.prob
  obtain ⟨i, e⟩ := avg _ V f hf.1
  obtain ⟨j, u⟩ := avg _ (reflected o.star V) _ (reflected_ordered hf)
  rw [← e, ← u]
  apply variance (μ := D.μ) i j _ c
  filter_upwards [hd.operators, hc] with a op h
  exact sector_second (v := before_rank M D G) (σ := o.star) a op h b.star V hf

#print axioms PhysicalSector.before_rank
#print axioms PhysicalSector.Averages
#print axioms PhysicalSector.before_average
#print axioms PhysicalSector.smeared_variance
end PhysicalSector
