import PatchGap.Predictor

/-! Identify the normalized mean on the original minimizing branch. The finite optimization problem is independent of the analytic continuation. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
variable [NeZero n]

open ActualNativeSignedRootedPredictor851 ActualNativeGeneratedFlatGap851
variable {S J : Type} [Fintype S] [Fintype J]
variable {T K I : Type} [Fintype T] [Fintype K] [Fintype I]
variable (p : Predictor n S T J K I) (V : Config n) (z : Coordinate n)
open Filter Topology
open ActualU1GaugeAdmissionU01

def Predictor.matrix (V : Config n) (h : S → SU2) (k : T → SU2) :=
  ∑ i, p.b.w i • wrap (h (p.b.left i)) (k (p.b.right i)) (word V (p.run i))

def Predictor.chosen (V : Config n) (Q : SU2) :=
  ∃ (h : S → SU2) (k : T → SU2), h p.b.r = 1 ∧ k p.b.s = 1 ∧
    minimal (p.l.inputs V) h ∧ minimal (p.r.inputs V) k ∧
    ∀ g, loss (p.matrix V h k) Q ≤ loss (p.matrix V h k) g

def Bond.good (b : Bond S T I) (x : Input S T I) :=
    0 < squared (b.mean x) ∧
    (paired x.1 → frame b.r x.1 b.r = 1 ∧ minimal x.1 (frame b.r x.1) ∧
      ∀ h, h b.r = 1 → minimal x.1 h → h = frame b.r x.1) ∧
    (paired x.2.1 → frame b.s x.2.1 b.s = 1 ∧ minimal x.2.1 (frame b.s x.2.1) ∧
      ∀ h, h b.s = 1 → minimal x.2.1 h → h = frame b.s x.2.1)

theorem Predictor.mean_eq : p.b.mean (p.input V) =
    p.matrix V (frame p.b.r (p.l.inputs V)) (frame p.b.s (p.r.inputs V)) := by
  simp only [Bond.mean,Bond.sample,input,add_sub_cancel,matrix]

theorem Predictor.realized (ok : p.b.good (p.input V)) :
    (∃ Q, p.chosen V Q) ∧
    ∀ Q, p.chosen V Q ↔ fundamental Q = normalize (p.b.mean (p.input V)) := by
  obtain ⟨a,b,c⟩ := ok
  obtain ⟨hl,ml,ul⟩ := b (p.l.paired V)
  obtain ⟨hr,mr,ur⟩ := c (p.r.paired V)
  obtain ⟨q,e⟩ := normalized_link (p.mean_real V) a
  have m : p.chosen V q := by
    refine ⟨_,_,hl,hr,ml,mr,fun g => ?_⟩
    have d := (closest e a g).1
    rw [mean_eq] at d
    exact d
  refine ⟨⟨q,m⟩,fun g => ⟨?_,?_⟩⟩
  · rintro ⟨h,k,r,s,d,f,l⟩
    have u := l q
    rw [ul h r d,ur k s f] at u
    have cmp := closest e a g
    rw [mean_eq] at cmp
    rw [← cmp.2.mp (le_antisymm cmp.1 u)]
    exact e
  intro w
  have k : g = q := ActualSU2HaarU01.mat_injective (w.trans e.symm)
  rwa [k]

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.Predictor.matrix
#print axioms XuGap.PatchGap.Predictor.chosen
#print axioms XuGap.PatchGap.Bond.good
#print axioms XuGap.PatchGap.Predictor.mean_eq
#print axioms XuGap.PatchGap.Predictor.realized
