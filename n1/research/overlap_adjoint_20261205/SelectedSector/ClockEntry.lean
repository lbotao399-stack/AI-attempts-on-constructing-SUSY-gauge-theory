import SelectedSector.WordPolynomial

/-! Each compact test is a single vacuum word after reversing the bra.
The literal adjoint acts on the test function and the field label.
The two clock meshes and the polynomial coefficients are independent. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {ι : Type} {F : ContinuumFields S.resolution ι}
variable {m : ℕ} {e : ℝ} (d : TimeWeights m e)
    (q : PolynomialWords F) (x y : List (ActualGroundAtom F))

def vacuumWord (F : ContinuumFields S.resolution ι) (w : List (ActualGroundAtom F)) :=
  ⟪(F.vacuum:H),value F w⟫_ℂ

def clockEntry (d : TimeWeights m e) (q : PolynomialWords F)
    (x y : List (ActualGroundAtom F)) (i j : ℕ) (f : List (ActualGroundAtom F) → ℂ) : ℂ :=
  ∑ a ∈ (d.a i).support, (conj (d.a i a)) *
    ∑ b ∈ (d.a j).support, d.a j b *
      ∑ u ∈ q.support, q u * f (folded (shiftedWord x i a) (u ++ shiftedWord y j b))

theorem clockEntry_read {A : CoreField S.resolution.smooth} (h : exactWords q A) (i j : ℕ) :
    clockEntry d q x y i j (vacuumWord F) =
      ⟪(d.word x i:H),(A.act (d.word y j):H)⟫_ℂ := by
  rw [clockEntry,TimeWeights.word,TimeWeights.word,Submodule.coe_sum,sum_inner]
  apply Finset.sum_congr rfl
  intro a _
  rw [Submodule.coe_smul,inner_smul_left,smoothWord_read]
  congr 1
  rw [map_sum,Submodule.coe_sum,inner_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [map_smul,Submodule.coe_smul,inner_smul_right,h.act,inner_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  rw [inner_smul_right,vacuumWord,folded_inner F rfl]

variable {D K : Type*} {p : Filter D} {c : D → Filter K}
    {f : D → K → List (ActualGroundAtom F) → ℂ}

def WordLimits (F : ContinuumFields S.resolution ι) (p : Filter D)
    (c : D → Filter K) (f : D → K → List (ActualGroundAtom F) → ℂ) : Prop :=
  ∀ w, OrderedLimit p c (fun r k => f r k w) (vacuumWord F w)

theorem WordLimits.clock (h : WordLimits F p c f) (i j : ℕ)
    {A : CoreField S.resolution.smooth} (v : exactWords q A) :
    OrderedLimit p c (fun r k => clockEntry d q x y i j (f r k))
      ⟪(d.word x i:H),(A.act (d.word y j):H)⟫_ℂ := by
  rw [←clockEntry_read d q x y v i j]
  unfold clockEntry
  refine OrderedLimit.sum _ _ _ fun a _ => OrderedLimit.scale ?_ _
  refine OrderedLimit.sum _ _ _ fun b _ => OrderedLimit.scale ?_ _
  exact OrderedLimit.sum _ _ _ fun u _ => (h _).scale _

theorem WordLimits.gram (h : WordLimits F p c f) (r : ℕ → List (ActualGroundAtom F)) :
    Entrywise p c (fun i => value F (r i)) 1
      (fun D t i j => f D t (folded (r i) (r j))) := by
  intro i j
  rw [ContinuousLinearMap.one_apply,←folded_inner F rfl]
  exact h _

#print axioms XuGap.SelectedSector.vacuumWord
#print axioms XuGap.SelectedSector.clockEntry
#print axioms XuGap.SelectedSector.clockEntry_read
#print axioms XuGap.SelectedSector.WordLimits
#print axioms XuGap.SelectedSector.WordLimits.clock
#print axioms XuGap.SelectedSector.WordLimits.gram
end XuGap.SelectedSector
