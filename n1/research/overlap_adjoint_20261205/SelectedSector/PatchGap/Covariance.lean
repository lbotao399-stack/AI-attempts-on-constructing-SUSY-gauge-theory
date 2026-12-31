import PatchGap.Compete

/-! The two-frame connector minimizer transforms only at the two physical roots, including paths crossing a seam or using a positive coordinate more than once. -/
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

variable (g : Site n → SU2)

def Predictor.start := p.l.site p.b.r
def Predictor.finish := p.r.site p.b.s

omit [Fintype S] [Fintype T] in
theorem Predictor.matrix_gauge (h : S → SU2) (k : T → SU2) :
    p.matrix (gauge g V) (p.l.move p.b.r g h) (p.r.move p.b.s g k) =
      wrap (g p.start) (g p.finish) (p.matrix V h k) := by
  have e (i : I) : word (gauge g V) (p.run i) =
      wrap (g (p.l.site (p.b.left i))) (g (p.r.site (p.b.right i))) (word V (p.run i)) :=
    transport_word g V (p.ends i)
  simp only [matrix,e,Fan.move,sandwich]
  simp only [wrap,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc]
  rfl

theorem Predictor.chosen_gauge {q : SU2} (h : p.chosen V q) :
    p.chosen (gauge g V) (transport (g p.start) (g p.finish) q) := by
  obtain ⟨l,r,e,f,m,n',a⟩ := h
  refine ⟨_,_,p.l.rooted g _ e,p.r.rooted g _ f,p.l.minimum g V _ m,p.r.minimum g V _ n',?_⟩
  intro k
  obtain ⟨w,rfl⟩ := (transport_bij (g p.start) (g p.finish)).2 k
  rw [matrix_gauge,loss_move,loss_move]
  exact a w

theorem gauge_back : gauge g⁻¹ (gauge g V) = V := by
  funext e
  simp [gauge,mul_assoc]

theorem Predictor.chosen_iff {q : SU2} :
    p.chosen (gauge g V) (transport (g p.start) (g p.finish) q) ↔ p.chosen V q := by
  refine ⟨fun k => ?_,p.chosen_gauge V g⟩
  have d := p.chosen_gauge _ g⁻¹ k
  have e (a b w : SU2) : transport a⁻¹ b⁻¹ (transport a b w) = w := by
    simpa only [inv_inv] using transport_back a⁻¹ b⁻¹ w
  rw [gauge_back,Pi.inv_apply,Pi.inv_apply,e] at d
  exact d

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.Predictor.start
#print axioms XuGap.PatchGap.Predictor.finish
#print axioms XuGap.PatchGap.Predictor.matrix_gauge
#print axioms XuGap.PatchGap.Predictor.chosen_gauge
#print axioms XuGap.PatchGap.gauge_back
#print axioms XuGap.PatchGap.Predictor.chosen_iff
