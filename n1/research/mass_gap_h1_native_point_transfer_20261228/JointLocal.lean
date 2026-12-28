import D4Bridge.JointVacuum

/-! Locality passes to joint limits on a fixed input band. Subtracting one local polynomial preserves this locality. The small difference admits a direct spatial estimate. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open Real
open scoped ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {S : JointSpectrum H}
    {X : ContinuumSector S Λ ι} {O : Set Momentum} {p q : Bool}
    {F : CoreField S.resolution.smooth} {A B : H →L[ℂ] H} {d r R : ℝ} {e : GapScale}

theorem inputPair_sub (a : inputPair X O p d A B) (h : LocalCorePair X.fields O p F) :
    inputPair X O p d (A - F.inputOp d) (B - F.reverse.inputOp d) := by
  have h₀ : (F.inputOp d,F.reverse.inputOp d) ∈ polynomialInputs X O p d := ⟨F,h,rfl⟩
  exact (polynomialInputs X O p d).topologicalClosure.sub_mem a
    (show (F.inputOp d,F.reverse.inputOp d) ∈ (polynomialInputs X O p d).topologicalClosure from
      subset_closure h₀)

theorem inputPair_vector (a : inputPair X (closedBall 0 r) p d A B)
    (x : Momentum) (v : H) :
    LocalVector X.fields (closedBall x r) p ((S.input d).includeBand v)
      (S.transport x A v) (S.transport x B v) := by
  obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp
    (show (A,B) ∈ closure (polynomialInputs X (closedBall 0 r) p d : Set _) from a)
  have hc : Continuous (fun U : H →L[ℂ] H => S.transport x U v) := by fun_prop
  refine LocalVector.limit (f:=fun n => S.transport x (f n).1 v)
    (g:=fun n => S.transport x (f n).2 v) ?_ ((hc.tendsto _).comp ht.fst_nhds)
      ((hc.tendsto _).comp ht.snd_nhds)
  intro n
  obtain ⟨G,hG,he⟩ := hf n
  simp only [he,← mapped_input]
  have hs : LocalCorePair X.fields (closedBall x r) p ((S.shiftSymmetry x).map G) :=
    ⟨poly_ball hG.1 _,poly_ball hG.2 _⟩
  exact hs.localize _

theorem inputPair_anti (a : inputPair X (closedBall 0 r) true d A B)
    (x y : Spatial) (h : 6*r < ‖y-x‖) (v : H) :
    ⟪S.transport (spaceVector x) A v,S.transport (spaceVector y) A v⟫_ℂ +
    ⟪S.transport (spaceVector y) B v,S.transport (spaceVector x) B v⟫_ℂ = 0 := by
  have hs : apart (closedBall (spaceVector x) r) (closedBall (spaceVector y) r) := by
    simpa only [zero_add] using shifted_apart 0 h
  exact (inputPair_vector a (spaceVector x) v).anti (inputPair_vector a (spaceVector y) v) hs

theorem inputPair_cost (a : inputPair X (closedBall 0 r) true d A B)
    (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) {g : Spatial → ℂ}
    (hc : Continuous g) (hg : Integrable g) (hs : Integrable (fun x => ‖g x‖^2)) (v : H) :
    ‖∫ x, g x • S.transport (spaceVector x) A v‖^2 ≤
      2*‖v‖^2*(volume.real (closedBall (0:Spatial) (6*r)) * ∫ x, ‖g x‖^2) := by
  have hbound (T : H →L[ℂ] H) (h : ‖T‖ ≤ 1) (x : Spatial) :
      ‖S.transport (spaceVector x) T v‖ ≤ ‖v‖ := by
    simpa only [one_mul] using
      (S.transport (spaceVector x) T).le_of_opNorm_le ((S.transport_bound _ _).trans h) v
  have ca := (S.transport_cont A v).comp spaceVector.continuous
  have cb := (S.transport_cont B v).comp spaceVector.continuous
  refine odd_spatial_sq (A:=fun x => S.transport (spaceVector x) A v)
    (B:=fun x => S.transport (spaceVector x) B v) (by positivity)
    (fun x y h => inputPair_anti a x y h v) ?_ hc hs
    (spatial_smear_integrable hg ca (hbound A ha)) ca
    (spatial_smear_integrable (spatial_smear_conj hg hc) cb (hbound B hb)) cb
  intro x y
  rw [two_mul,pow_two]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_inner_le_norm _ _).trans (mul_le_mul (hbound A ha x) (hbound A ha y)
      (norm_nonneg _) (norm_nonneg _)))
    ((norm_inner_le_norm _ _).trans (mul_le_mul (hbound B hb y) (hbound B hb x)
      (norm_nonneg _) (norm_nonneg _))))

#print axioms XuGap.NativeSchwartz.inputPair_sub
#print axioms XuGap.NativeSchwartz.inputPair_vector
#print axioms XuGap.NativeSchwartz.inputPair_anti
#print axioms XuGap.NativeSchwartz.inputPair_cost
end XuGap.NativeSchwartz
