import XuGap.ShortClosure

/-!
# Locality of the integrated Wilson word after the short time smear

The finite combinations approximating the finite part have bounded
norm in E. The sum of the norms of their individual terms need not
stay bounded. The column bound is applied to the combination.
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
variable (cut : ℝ → E →L[ℂ] (H →L[ℂ] H))

def PolynomialCut : Prop :=
  ∃ m : ℕ, ∃ K : ℝ, 0 ≤ K ∧
    ∀ x : E, SliceGrowth (fun c => cut c x) m (K * ‖x‖)

variable {cut}

omit [CompleteSpace H] [NormedSpace ℝ E] [CompleteSpace E] in
theorem PolynomialCut.of_norm (hK : 0 ≤ K)
    (bound : ∀ j : ℕ, ‖cut (1+j)‖ ≤ K * (1+(j:ℝ))^m) :
    PolynomialCut cut := by
  refine ⟨m,K,hK,fun x => ⟨by positivity,fun j => ?_⟩⟩
  exact ((cut _).le_of_opNorm_le (bound j) x).trans_eq (by ring)

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem ShortSupport.span {s : Set E} (hs : ∃ x, x ∈ s)
    (h : ∀ x ∈ s, ShortSupport Z e r p (fun c => cut c x))
    {v : E} (hv : v ∈ Submodule.span ℂ s) :
    ShortSupport Z e r p (fun c => cut c v) := by
  induction hv using Submodule.span_induction with
  | mem _ hx => exact h _ hx
  | zero =>
    obtain ⟨x,hx⟩ := hs
    simpa only [zero_smul,map_zero] using (h x hx).smul 0
  | add _ _ _ _ a b =>
    simp only [map_add]
    exact a.add b
  | smul z _ _ a =>
    simp only [map_smul]
    exact a.smul z

theorem WilsonWord.short (M : WilsonWord E) (F : FinitePart) (hc : PolynomialCut cut)
    (h : ∀ t, 0 ≤ t → ShortSupport Z e r p (fun c => cut c (M.field t))) :
    ShortSupport Z e r p (fun c => cut c (M.integrated F)) := by
  obtain ⟨m,K,hk,w⟩ := hc
  obtain ⟨v,ht,hv⟩ := M.bounded_approx F (Submodule.span ℂ (M.field '' Ici 0))
    (fun t ht => Submodule.subset_span ⟨t,ht,rfl⟩)
  refine ShortSupport.limit (Y := fun i c => cut c (v i)) (fun i => ?_)
    (fun i => (w (v i)).enlarge le_rfl (mul_le_mul_of_nonneg_left (hv i).2 hk))
    (w _) (fun c _ => ((cut c).continuous.tendsto _).comp ht)
  apply ShortSupport.span (s := M.field '' Ici 0) ⟨_,0,mem_Ici.mpr le_rfl,rfl⟩ _ (hv i).1
  rintro _ ⟨t,ht,rfl⟩
  exact h _ ht

#print axioms XuGap.PolynomialCut.of_norm
#print axioms XuGap.ShortSupport.span
#print axioms XuGap.WilsonWord.short

end XuGap
