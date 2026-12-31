import ChargeLimit.WardContinuity
import ChargeLimit.WardCriterion

/-! Countable scalar Ward tests before a spectral hypothesis. Kets are
arbitrary finite lists from a countable dense alphabet. No separately
specified list of bras, adjoint matrix entries or graph norms is needed. -/
noncomputable section
open Paper
namespace ChargeLimit.GNS.Ward
open Physical Ordered Realization
variable (B : TestFamily) {T : QuantumTheory} {W : SectorBase T}
  {m : Word → ℂ} {z y w : ℂ}

def error (m : Word → ℂ) (z y w : ℂ) (i : B.Insertion) (b : B.Code) : ℝ :=
  square m (equation z y w i.1 i.2.1 i.2.2 (ket (B.decode b)))

structure Counted (m : Word → ℂ) (z y w : ℂ) : Prop where
  nonzero : w ≠ 0
  vacuum : vacuumTest m z y = 0
  equations : ∀ i b, error B m z y w i b = 0

theorem Tests.counted (h : Tests m z y w) : Counted B m z y w :=
  ⟨h.nonzero,h.vacuum,fun i b => h.equations i.1 _ (B.inside i.1 i.2.1.property)
    i.2.2 _ (B.compact b)⟩

lemma decoded (W : SectorBase T) (h : Counted B (vacuumNumber (kinBase W)) z y w)
    (n : ℕ) (f : Test) (hf : f ∈ supported n) (s : Slot) (b : B.Code) :
    Moment.operator n f z y w 1 s T (vec (kinBase W) (B.decode b)) = 0 := by
  let v := vec (kinBase W) (B.decode b)
  apply Subtype.ext
  rw [Submodule.coe_zero]
  have hc := isClosed_eq ((path_insertion W z y w n s v).continuous) (continuous_const (y:=(0:T.H)))
  refine closure_minimal ?_ hc (B.dense n hf)
  intro g hg
  have he := (square_zero W n g s (B.decode b)).mp (h.equations ⟨n,⟨g,hg⟩,s⟩ b)
  exact congrArg T.domain.subtype he

lemma all_kets (W : SectorBase T) {A C : Op T} (ha : Adj A C)
    (he : ∀ b : B.Code, A (vec (kinBase W) (B.decode b)) = 0) :
    ∀ v, A (vec (kinBase W) v) = 0 := by
  apply B.extend_word (fun v => A (vec (kinBase W) v) = 0) _ he
  intro u v l
  have hu : Physical.Regular (fun f => vec (kinBase W) (u ++ (l,f)::v)) := by
    simp only [vec,product_append,product,Module.End.mul_apply]
    exact (regular_field W l _).apply (product_adj (kinBase W) u)
  have hc := isClosed_eq (hu.apply ha).continuous (continuous_const (y:=(0:T.H)))
  convert hc using 1
  exact Set.ext fun f => ⟨fun h => congrArg T.domain.subtype h,fun h => Subtype.ext h⟩

theorem counted_iff (hl : LocalMoments m) :
    Counted B m z y w ↔ Tests m z y w := by
  refine ⟨?_,Tests.counted B⟩
  obtain ⟨T,W,_,he⟩ := hl.cyclic
  rw [← he]
  intro h
  refine ⟨h.nonzero,h.vacuum,?_⟩
  intro n f hf s v _
  apply (square_zero W n f s v).mpr
  have ha := (Moment.operator_form n (supported.compact hf) z y w 1 s).degree
  exact all_kets B W (Moment.mate_adj ha (kinBase W)) (decoded B W h n f hf s) v

end ChargeLimit.GNS.Ward
