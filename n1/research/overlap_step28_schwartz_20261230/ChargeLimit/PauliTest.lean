import ChargeLimit.AxisData

/-! Four Euclidean derivatives and spinor positivity, exactly
equivalent to the finite-step test for a causal tube evolution. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D E : Type} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t : ℝ}
open Complex
open Spectral

theorem PauliTest.tangent (h : PauliTest G S) (w : ShiftLaw G S) (hg : Gram G) :
    Tangent G S where
  time t ht x := by
    obtain ⟨_,he,_⟩ := h t ht x
    exact he.time.differentiableAt
  positive t ht x := by
    obtain ⟨p,he,hp⟩ := h t ht x
    rw [he.energy]
    exact ((Spectral.cone_iff p).mpr hp).1
  direction t ht x a := by
    obtain ⟨p,he,hp⟩ := h t ht x
    rw [he.energy]
    exact ⟨spacePair p a,he.direction w hg ht a,pair_bound ((Spectral.cone_iff p).mpr hp) a⟩

theorem PauliTest.step (h : PauliTest G S) (w : ShiftLaw G S) (hg : Gram G) :
    StepTest G S := (h.tangent w hg).step w hg

namespace ShiftLaw
variable (w : ShiftLaw G S) (hg : Gram G)
include w hg

lemma axes (b : StepTest G S) (ht : 0 < t) (x : D) :
    ∃ p, Axes G S t x p := by
  have h := (w.tangent_iff hg).mp b
  choose q hq _ using fun i => h.direction t ht x (spatialAxis i)
  let p := Fin.snoc (α:=fun _ : Fin 4 => ℝ) (fun i => -q i) (dissipation G S t x)
  have he (i : Fin 3) : -p i.castSucc = q i := by simp [p]
  have ht' : p 3 = dissipation G S t x := Fin.snoc_last _ _
  refine ⟨p,⟨by rw [ht']; exact h.temporal ht x,?_⟩⟩
  intro i
  rw [he]
  exact hq i

theorem pauli_iff : StepTest G S ↔ PauliTest G S := by
  refine ⟨fun b t ht x => ?_,fun h => h.step w hg⟩
  obtain ⟨p,hp⟩ := w.axes hg b ht x
  have h := (w.tangent_iff hg).mp b
  refine ⟨p,hp,(Spectral.cone_iff p).mp (cone_of_speed (hp.energy ▸ h.positive t ht x) ?_)⟩
  intro a
  obtain ⟨q,hq,hb⟩ := h.direction t ht x a
  have he := ofReal_injective (mul_left_cancel₀ I_ne_zero ((hp.direction w hg ht a).unique hq))
  rwa [he,← hp.energy]

theorem evolution_iff : PauliTest G S ↔ Nonempty (Evolution hg.carrier S) :=
  ⟨fun h => ⟨w.evolution hg.carrier (h.step w hg)⟩,
    fun ⟨V⟩ => (w.pauli_iff hg).mp V.words.test⟩

end ShiftLaw
end ChargeLimit.Heat
