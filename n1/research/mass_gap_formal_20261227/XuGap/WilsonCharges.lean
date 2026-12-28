import XuGap.WilsonSupport

/-!
# Both supercharge variations survive finite-part integration

Only integer-cut polynomial growth is used. Multiplication by
the compressed charge costs at most one additional integer power.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {Ω : H} {e : GapScale}
    {D B A : ℝ → H →L[ℂ] H} {m k n : ℕ} {C K L : ℝ}
    {f : TimeTest} {p : Bool} {r : ℝ}
    {h : SliceGrowth D m C} {g : SliceGrowth B k K} {a : SliceGrowth A n L}
variable {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {Z : ContinuumSector J Λ ι}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [CompleteSpace E]
variable {Q : ℝ → H →L[ℂ] H} {u : WeylPair}
    {cut : ℝ → E →L[ℂ] (H →L[ℂ] H)}

omit [CompleteSpace H] [NormedSpace ℝ E] [CompleteSpace E] in
theorem PolynomialCut.variation (a : PolynomialCut cut)
    (hq : ∀ c, 0 < c → ‖Q c‖ ≤ 2 * Real.sqrt c) :
    PolynomialCut (fun c => (bandAct (Q c) false).comp (cut c)) := by
  obtain ⟨m,K,hk,w⟩ := a
  refine ⟨m+1,4*K,by positivity,fun x => ⟨by positivity,fun j => ?_⟩⟩
  let c := (1+(j:ℝ))
  have hc : 1 ≤ c := by simp [c]
  have hc' := zero_lt_one.trans_le hc
  have hs : Real.sqrt c ≤ c := by nlinarith [Real.sq_sqrt hc'.le]
  change ‖rotatedAction (Q c) false (cut c x)‖ ≤ _
  exact (rotated_norm _ _ _).trans ((mul_le_mul
    (mul_le_mul_of_nonneg_left ((hq c hc').trans
      (mul_le_mul_of_nonneg_left hs (by norm_num))) (by norm_num))
    ((w x).poly j) (norm_nonneg _) (by positivity)).trans_eq (by unfold c; ring))

def InnerSupport (Z : ContinuumSector J Λ ι) (e : GapScale) (r : ℝ) (u : WeylPair)
    (D : ℝ → H →L[ℂ] H) : Prop :=
  ShortSupport Z e r true (variationSlice (Z.columnQ e u) D) ∧
  ShortSupport Z e r true (variationSlice (Z.columnBar e u) D)

theorem InnerSupport.add (a : InnerSupport Z e r u A) (d : InnerSupport Z e r u D) :
    InnerSupport Z e r u (A+D) := by
  have w (P : ℝ → H →L[ℂ] H) :
      variationSlice P (A+D) = variationSlice P A + variationSlice P D := by
    funext c
    simp [variationSlice]
  rw [InnerSupport,w,w]
  exact ⟨a.1.add d.1,a.2.add d.2⟩

theorem InnerSupport.smul (d : InnerSupport Z e r u D) (z : ℂ) :
    InnerSupport Z e r u (z • D) := by
  constructor
  · change ShortSupport _ _ _ _ _
    rw [show variationSlice (Z.columnQ e u) (z • D) = z • variationSlice (Z.columnQ e u) D
      by funext c; simp [variationSlice]]
    exact d.1.smul z
  change ShortSupport _ _ _ _ _
  rw [show variationSlice (Z.columnBar e u) (z • D) = z • variationSlice (Z.columnBar e u) D
    by funext c; simp [variationSlice]]
  exact d.2.smul z

theorem WilsonWord.inner_support (M : WilsonWord E) (F : FinitePart) (hc : PolynomialCut cut)
    (hu : spinRay u 0 = 1)
    (h : ∀ t, 0 ≤ t → InnerSupport Z e r u (fun c => cut c (M.field t))) :
    InnerSupport Z e r u (fun c => cut c (M.integrated F)) :=
  ⟨M.short F (hc.variation (Q := Z.columnQ e u) (fun _ he => (Z.column_bound e u he hu).1))
      (fun t ht => (h t ht).1),
   M.short F (hc.variation (Q := Z.columnBar e u) (fun _ he => (Z.column_bound e u he hu).2))
      (fun t ht => (h t ht).2)⟩

#print axioms XuGap.PolynomialCut.variation
#print axioms XuGap.InnerSupport.add
#print axioms XuGap.InnerSupport.smul
#print axioms XuGap.WilsonWord.inner_support

end XuGap
