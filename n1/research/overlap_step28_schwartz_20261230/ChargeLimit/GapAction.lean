import ChargeLimit.JetLine
import ChargeLimit.FluxGeneration

/-! Only the words already covered by a Ward identity can
be used in its positivity argument. This restriction persists
through the mixed relation and both orientations of reflection. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat.Gaps
open Complex Flux
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {G : Entries D} {S : ℝ → Three → D → D} {t r : ℝ}
variable {q : Action D} {χ : Fin 3} {x y : D} {i : Fin 2} {L : Submodule ℂ D}

structure Calculus (G : Entries D) (S : ℝ → Three → D → D) (q : Action D) (χ : Fin 3) :
    Prop where
  gram : Gram G
  shifts : ShiftLaw G S
  built : ∀ x, q.Built x
  commute : ∀ x, q.lower χ.castSucc (q.lower 3 x) = q.lower 3 (q.lower χ.castSucc x)
  time : ∀ t, 0 < t → ∀ x y, HasDerivAt (fun s => G x (S s 0 y))
    (-G x (S t 0 (q.lower 3 y))) t
  space : ∀ k : Fin 3, ∀ t, 0 < t → ∀ x y r,
    HasDerivAt (orbitEntry G S t (spatialAxis k) x y)
      (I * G x (S t (r • spatialAxis k) (q.lower k.castSucc y))) r

structure Preserves (q : Action D) (χ : Fin 3) (L : Submodule ℂ D) : Prop
    extends Jets.Stable (q.lower 3) (q.lower χ.castSucc) L where
  left : ∀ i x, x ∈ L → q.left i x ∈ L
  right : ∀ i x, x ∈ L → q.right i x ∈ L

def MatesOn (G : Entries D) (S : ℝ → Three → D → D) (q : Action D) (L : Submodule ℂ D) :=
  ∀ t, 0 < t → ∀ i, ∀ x ∈ L, ∀ y ∈ L,
    G x (S t 0 (q.left i y)) = G (q.right i x) (S t 0 y)

namespace Calculus
variable (b : Calculus G S q χ)
include b

theorem motion : Jets.Motion G S (q.lower 3) (q.lower χ.castSucc) (spatialAxis χ) :=
  ⟨b.gram,b.shifts,by simp [spatialAxis],b.commute,b.time,b.space χ⟩

theorem coordinates (ht : 0 < t) (x : D) :
    Coordinates G S t x (q.components G S t x) := by
  refine ⟨b.time t ht x x,fun k => ?_⟩
  simpa only [zero_smul,Action.components] using b.space k t ht x x 0

lemma swap (h : MatesOn G S q L) (ht : 0 < t) (i : Fin 2) (hx : x ∈ L) (hy : y ∈ L) :
    G x (S t 0 (q.right i y)) = G (q.left i x) (S t 0 y) := by
  rw [b.shifts.swapped b.gram ht,neg_zero,← h t ht i y hy x hx,
    b.shifts.swapped b.gram ht 0 (q.left i x),neg_zero,star_star]

theorem reading (p : Preserves q χ L) (h : MatesOn G S q L)
    (ht : 0 < t) (hx : x ∈ L) :
    Reading G S t x (raise (q.components G S t x)) 1 (fun _ => q.readings x) where
  scale := one_pos
  jl i j := by
    simp only [Action.readings,h t ht i x hx _ (p.right j x hx),sub_self]
    exact tendsto_const_nhds
  jr i j := by
    simp only [Action.readings,b.swap h ht j hx (p.left i x hx),sub_self]
    exact tendsto_const_nhds
  mixed i j := by
    simp only [q.mixed b.shifts b.gram ht (b.built x) (b.coordinates ht x) i j,
      ofReal_one,one_mul]
    exact tendsto_const_nhds

theorem positive (p : Preserves q χ L) (h : MatesOn G S q L) :
    Jets.Positive G S (q.lower 3) (q.lower χ.castSucc) L :=
  ⟨p.toStable,fun x hx _ ht => b.motion.from_flux ht
    ((b.coordinates ht x).axes b.shifts b.gram ht) (b.reading p h ht hx)⟩

theorem patches (h : MatesOn G S q ⊤) : Patches G S :=
  fun t ht x => ⟨q,b.built x,fun i y z => h t ht i y trivial z trivial,b.coordinates ht x⟩

end Calculus
end ChargeLimit.Heat.Gaps
