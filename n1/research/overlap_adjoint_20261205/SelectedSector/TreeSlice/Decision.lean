import TreeSlice.Competitor

/-! Only the mandatory decisions of the physical sampling rule on the two strict branches are needed. All off-branch outcomes are allowed here. -/
namespace XuGap.TreeSlice
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 (chord)
open ActualNativeSignedRootedPredictor851 ActualNativeLocalGapRow851
open PatchGap (word letters letter gauge transport)
open AxialCopies (distance distance_one triangle left_iso right_iso)
open Filter Topology
open scoped Matrix.Norms.Operator
variable {n : ℕ} [NeZero n] {x y : Site n} {p q : List Step}
    {g : Site n → SU2} {U : Config n} {δ : ℝ}

open PatchGap (Fan Predictor Bond loss minimal price closeOn)
open AxialCopies (conversion conversion_nn weak_chord)
variable {S T J K I : Type} [Fintype S] [Fintype T] [Fintype J] [Fintype K] [Fintype I]
    {f : Fan n S J} {z : Predictor n S T J K I} {F C : ℕ} {d u : ℝ}

variable {v : SU2}

def obeys (z : Predictor n S T J K I) (U : Config n) (d u : ℝ) (v : SU2) :=
  ∃ (a : S → SU2) (b : T → SU2), a z.b.r = 1 ∧ b z.b.s = 1 ∧
    (test z.l z.b.r U d → minimal (z.l.inputs U) a) ∧
    (test z.r z.b.s U d → minimal (z.r.inputs U) b) ∧
    ((∃ q, loss (z.matrix U a b) q < u) → ∀ q, loss (z.matrix U a b) v ≤ loss (z.matrix U a b) q)

theorem admitted (h : z.chosen U v) (d u : ℝ) : obeys z U d u v := by
  obtain ⟨a,b,ha,hb,ma,mb,h⟩ := h
  exact ⟨a,b,ha,hb,fun _ => ma,fun _ => mb,fun _ => h⟩

def limit (b : Bond S T I) (F C : ℕ) :=
  scalarCost * (AxialCopies.mean_bound b (max F C)).choose * price (max F C)

theorem limit_nn (b : Bond S T I) (F C : ℕ) : 0 ≤ limit b F C :=
  mul_nonneg (mul_nonneg scalar_nn (AxialCopies.mean_bound _ _).choose_spec.1)
    (PatchGap.price_nn _)

structure Safe (z : Predictor n S T J K I) (U : Config n) (g : Site n → SU2)
    (F C : ℕ) (δ d u : ℝ) : Prop where
  weak : z.WeakPatch U g F C δ
  pair : 3*(F*(conversion*δ)) < d
  mean : limit z.b F C*δ < u

theorem selected (w : Safe z U g F C δ d u) (h : obeys z U d u v) : z.chosen U v := by
  obtain ⟨a,b,ha,hb,ma,mb,h⟩ := h
  obtain ⟨l,r⟩ := frames w.weak w.pair
  refine ⟨a,b,ha,hb,ma l,mb r,h ⟨_,(compete w.weak ha hb (ma l) (mb r)).trans_lt ?_⟩⟩
  simpa only [limit,mul_assoc] using w.mean

end
end XuGap.TreeSlice
#print axioms XuGap.TreeSlice.obeys
#print axioms XuGap.TreeSlice.admitted
#print axioms XuGap.TreeSlice.limit
#print axioms XuGap.TreeSlice.limit_nn
#print axioms XuGap.TreeSlice.Safe
#print axioms XuGap.TreeSlice.selected
