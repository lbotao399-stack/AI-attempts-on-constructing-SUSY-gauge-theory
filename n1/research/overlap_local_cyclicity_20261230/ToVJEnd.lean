import ToVJPositive
import ToVJShift
import ToVJRaw
import ToVJPulse

/-! A single scalar Euclidean insertion law generates the ordered-column identities. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open GoT GoT.Theory OsReflection FieldReconstruction
namespace GapWords
variable {T : Theory} {L P : Type} {R : Alphabet L} {M : Motion R}
  {A : Chart T M P} {h : List L → ℂ} {D : Probes T L}

theorem average_mul (c : ℂ) (r : ℝ → ℝ) (d : ℝ → ℂ) :
    c * OSInsertion.average r d = OSInsertion.average r (fun t => c * d t) := by
  unfold OSInsertion.average
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun t => mul_smul_comm _ _ _)

theorem readable (q : SimpleProbes A D) (b : Bulk A h) (a : L) (e : basic A a)
    (pos : ∀ x ∈ R.foot a, 0 < x 0) : Readable M h D a := by
  obtain ⟨p,f,hf,rfl⟩ := e
  obtain ⟨c,hc,Q⟩ := q p
  have hcomp : HasCompactSupport (c⁻¹ • f : Test) :=
    hf.comp_left (g := fun z : ℂ => c⁻¹ • z) (by simp)
  refine ⟨A.label p,c⁻¹ • f,hcomp,?_⟩
  intro τ hτ bound i u
  obtain ⟨d,cont,law⟩ := b p τ hτ i u
  have inside : ∀ x : E4, f x ≠ 0 → 0 < x 0 ∧ x 0 < (τ : ℝ) := by
    intro x hx
    have t : x ∈ R.foot (A.letter p f) := by
      rw [A.support]
      exact subset_tsupport _ hx
    exact ⟨pos x t,bound x t⟩
  refine ⟨fun t g => c * d t g,(law f hf inside).2.trans (rescale hc d _ _),?_⟩
  intro t ht lt g hg
  obtain ⟨η,r,y⟩ := Q g hg
  obtain ⟨K,v,k,m,l,w⟩ := localize r ht lt
  refine ⟨K,v,k,l,continuousOn_const.mul ((cont g hg).mono m),?_⟩
  filter_upwards [y,w] with n hn vn
  obtain ⟨φ,prod,letters,weights⟩ := hn
  have j : ∀ x : ℝ, η n (x-t) ≠ 0 → x ∈ Ioo 0 (τ : ℝ) := by
    intro x hx
    apply m
    apply (l.bump n).supp
    rw [vn]
    exact hx
  have dφ := law _ (OddLocal.compact_tr _ prod.1 (time t)) (in_slab prod _ _ j)
  constructor
  · intro o
    rw [letters,count,count,add_zero,Nat.mod_mod,A.parity p φ f]
  rw [probe_single A h D p g n φ c letters weights,dφ.2,tensor_mean prod _ _ j d,vn,
    average_mul]

theorem single : SingleClaim := by
  intro T L P R M A C h D J s o z c erase q b
  exact positive_probes M C h D J s o z c erase (basic A) (basic_shift A) (readable q b)

#print axioms GapWords.average_mul
#print axioms GapWords.readable
#print axioms GapWords.single
end GapWords
