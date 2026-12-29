import XuGap.Sprint12PhysicalWords
import XuGap.Sprint12FibreGraphs

/-!
# Raw word tests imply the full direct-integral graph identity

Cuts need to intertwine, but for charges only the raw word vectors are
tested. No interchange of unbounded operators with a direct integral is
assumed. The null set may depend on the word.
-/
noncomputable section
open Filter Topology MeasureTheory
namespace XuGap.Sprint12
variable {Λ : Type*} [MeasurableSpace Λ] {μ : Measure Λ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {E : Λ → Type*} [∀ a, NormedAddCommGroup (E a)] [∀ a, InnerProductSpace ℂ (E a)]
  [∀ a, CompleteSpace (E a)] {d : (a : Λ) → Submodule ℂ (E a)}
  {p : (a : Λ) → ℝ → E a →L[ℂ] E a}
  (J : Sections μ H E) (T : JointSpectrum H) (S : Superalgebra T.resolution.smooth)
  (g : IsTranslationGenerator T 0 (S.P 0))
  (s : (a : Λ) → Superalgebra (d a)) (c : ∀ a, EnergyCut ((s a).P 0) (p a))
  {V : Type*} [AddCommGroup V] [Module ℂ V]
  (L : V →ₗ[ℂ] T.resolution.smooth) (F : V → Index → H)
  (matchWord : ∀ w k, F w k = (realQ S k (L w) : H))
  (approx : ∀ x : T.resolution.smooth, ∃ u : ℕ → LinearMap.range L,
    Tendsto (fun n : ℕ => T.resolution.pieces.p 2 ((u n).val - x)) atTop (𝓝 0))
  (test : ∀ w, ∀ᵐ a ∂μ, column (s a) (J.read (L w) a) (fun k => J.read (F w k) a))
  (projs : ∀ (n : ℕ) (x : H), ∀ᵐ a ∂μ, J.read (T.cut n x) a = p a n (J.read x a))

omit [CompleteSpace H] in
include c test in
theorem wordFibreLimit {x : H} {y : Index → H}
    (h : (x,y) ∈ closure (Set.range fun w => ((L w : H),F w))) :
    ∀ᵐ a ∂μ, column (s a) (J.read x a) (fun k => J.read (y k) a) := by
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp h
  apply ae_all_iff.mpr
  intro k
  have tk : Tendsto (fun n => (u n).2 k) atTop (𝓝 (y k)) :=
    tendsto_pi_nhds.mp ht.snd_nhds k
  obtain ⟨b,hb,hx⟩ := J.subsequence ht.fst_nhds
  obtain ⟨v,hv,hy⟩ := J.subsequence (tk.comp hb.tendsto_atTop)
  have every : ∀ᵐ a ∂μ, ∀ n : ℕ,
      (J.read (u n).1 a,J.read ((u n).2 k) a) ∈ (op (realQ (s a) k)).closure.graph := by
    apply ae_all_iff.mpr
    intro n
    obtain ⟨w,hw⟩ := hu n
    rw [← hw]
    filter_upwards [test w] with a ha
    exact ha k
  filter_upwards [hx,hy,every] with a ha ha' hm
  refine (realPair (s a) (c a) k).closable.closure_isClosed.mem_of_tendsto
    ((ha.comp hv.tendsto_atTop).prodMk_nhds ha') ?_
  exact Eventually.of_forall fun n => hm (b (v n))

include test projs matchWord approx c g

omit [CompleteSpace H] in
theorem cutReadOfWords (k : Index) :
    CutRead J S g.cutoff s c (realQ S k) (fun a => realQ (s a) k) := by
  refine ⟨projs, ?_⟩
  intro n x
  let u := cut g.cutoff n x
  let y := fun i => (realQ S i u : H)
  have h : ((u : H),y) ∈ closure (Set.range fun w => ((L w : H),F w)) := by
    rw [wordClosure T S g L F matchWord approx]
    exact subset_closure ⟨u,rfl⟩
  have hy : T.cut n (y k) = y k := (realPair S g.cutoff k).left n x
  filter_upwards [wordFibreLimit J T s c L F test h, projs n x, projs n (y k)]
    with a ha hx hy'
  have eq : cut (c a) n (J.read u a) = cut (c a) n (J.read x a) := by
    apply Subtype.ext
    change p a n (J.read (T.cut n x) a) = p a n (J.read x a)
    rw [hx,(c a).idem n (Nat.cast_nonneg n)]
  have e := (realPair (s a) (c a) k).graphCut (ha k) n
  rw [eq, ← hy', hy] at e
  exact e

theorem rawFibreGraph (x : H) (y : Index → H) :
    (x,y) ∈ closure (Set.range fun w => ((L w : H),F w)) ↔
      ∀ᵐ a ∂μ, column (s a) (J.read x a) (fun k => J.read (y k) a) := by
  rw [wordClosure T S g L F matchWord approx]
  exact fibreColumn J S g.cutoff s c
    (cutReadOfWords J T S g s c L F matchWord approx test projs) x y

theorem rawFibreDomain (x : H) :
    x ∈ (half T).domain ↔ ∃ y : Index → H,
      ∀ᵐ a ∂μ, column (s a) (J.read x a) (fun k => J.read (y k) a) := by
  rw [halfDomain T S g]
  exact fibreDomain J S g.cutoff s c
    (cutReadOfWords J T S g s c L F matchWord approx test projs) x

theorem rawCost {x z : H} {y : Index → H} (hz : (x,z) ∈ (half T).graph)
    (hy : ∀ᵐ a ∂μ, column (s a) (J.read x a) (fun k => J.read (y k) a)) :
    (∑ k, ‖y k‖^2) = 8 * ‖z‖^2 ∧
      ∀ᵐ a ∂μ, (∑ k, ‖J.read (y k) a‖^2) = 8 * energy (s a) (c a) (J.read x a) := by
  have h := (rawFibreGraph J T S g s c L F matchWord approx test projs x y).mpr hy
  refine ⟨halfCost T S g ((wordGraph T S g L F matchWord approx x y).mp h) hz, ?_⟩
  filter_upwards [hy] with a ha
  exact jointCost (s a) (c a) ha

end XuGap.Sprint12

#print axioms XuGap.Sprint12.wordFibreLimit
#print axioms XuGap.Sprint12.cutReadOfWords
#print axioms XuGap.Sprint12.rawFibreGraph
#print axioms XuGap.Sprint12.rawFibreDomain
#print axioms XuGap.Sprint12.rawCost
