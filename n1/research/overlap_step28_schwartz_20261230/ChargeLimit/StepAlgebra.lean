import ChargeLimit.CharacterTest
import ChargeLimit.EdgeDifference

/-! The joint commutative algebra of time-separated spatial steps.
No real-time group or spatial infinitesimal generator is given. -/
noncomputable section
open Paper Filter MeasureTheory Set Complex WeakDual
open scoped Topology InnerProductSpace SchwartzMap FourierTransform ContDiff
namespace ChargeLimit.Heat
open Spectral
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {K : Flow E} {s t : ℝ}
variable {J : ℝ → Three → EndOp E}

structure Equations (J : ℝ → Three → EndOp E) : Prop where
  join : ∀ s t, 0 < s → 0 < t → ∀ a b, J (s+t) (a+b) = J s a * J t b
  reflect : ∀ t, 0 < t → ∀ a, star (J t a) = J t (-a)
  bound : ∀ t, 0 < t → ∀ a, ‖J t a‖ ≤ 1
  recover : ∀ v, Tendsto (fun t => J t 0 v) (𝓝[>] 0) (𝓝 v)

namespace Equations
variable (h : Equations J)

def commutant (J : ℝ → Three → EndOp E) :=
  StarSubalgebra.centralizer ℂ {b | ∃ t, 0 < t ∧ ∃ a, J t a = b}

def algebra (_h : Equations J) :=
  StarSubalgebra.centralizer ℂ (commutant J : Set (EndOp E))

include h in
lemma commutes {b : EndOp E} :
    b ∈ commutant J ↔ ∀ t, 0 < t → ∀ a, J t a * b = b * J t a := by
  rw [commutant,StarSubalgebra.mem_centralizer_iff]
  constructor
  · intro hb t ht a
    exact (hb _ ⟨t,ht,a,rfl⟩).1
  · rintro hb _ ⟨t,ht,a,rfl⟩
    exact ⟨hb _ ht _,by rw [h.reflect t ht,hb _ ht]⟩

lemma mem {b : EndOp E} :
    b ∈ h.algebra ↔ ∀ c ∈ commutant J, c * b = b * c := by
  rw [algebra,StarSubalgebra.mem_centralizer_iff]
  exact ⟨fun hb c hc => (hb c hc).1,fun hb c hc => ⟨hb c hc,hb _ (star_mem hc)⟩⟩

lemma step_mem (ht : 0 < t) (a : Three) : J t a ∈ h.algebra :=
  h.mem.mpr fun _ hb => (h.commutes.mp hb _ ht a).symm

lemma contained : h.algebra ≤ commutant J := by
  intro b hb
  refine h.commutes.mpr fun t ht a => h.mem.mp hb _ (h.commutes.mpr ?_)
  intro s hs b
  rw [← h.join s t hs ht,← h.join t s ht hs,add_comm s t,add_comm b a]

instance closed : IsClosed (h.algebra : Set (EndOp E)) := by
  rw [algebra,StarSubalgebra.coe_centralizer]
  exact Set.isClosed_centralizer _

instance commutative : CommCStarAlgebra h.algebra where
  mul_comm a b := Subtype.ext (h.mem.mp b.property _ (h.contained a.property))

abbrev Character (h : Equations J) := Comparisons.Character h.algebra

def step (h : Equations J) (t : ℝ) (a : Three) : h.algebra :=
  if ht : 0 < t then ⟨J t a,h.step_mem ht a⟩ else 0

lemma val (ht : 0 < t) (a : Three) : (h.step t a).val = J t a := by
  rw [step,dif_pos ht]

lemma step_mul (hs : 0 < s) (ht : 0 < t) (a b : Three) :
    h.step (s+t) (a+b) = h.step s a * h.step t b := by
  apply Subtype.ext
  change (h.step _ _).val = (h.step _ _).val * (h.step _ _).val
  rw [h.val (add_pos hs ht),h.val hs,h.val ht,h.join s t hs ht]

lemma step_star (ht : 0 < t) (a : Three) : star (h.step t a) = h.step t (-a) := by
  apply Subtype.ext
  change star (h.step _ _).val = (h.step _ _).val
  rw [h.val ht,h.val ht,h.reflect t ht]

lemma step_bound (ht : 0 < t) (a : Three) : ‖h.step t a‖ ≤ 1 := by
  change ‖(h.step _ _).val‖ ≤ 1
  rw [h.val ht]
  exact h.bound t ht a

lemma step_difference (hD : Difference J) (φ : h.Character)
    (ht : 0 < t) (a : Three) (ha : ‖a‖ ≤ t) :
    ‖φ (h.step t a) - φ (h.step t 0)‖ ≤ ‖1 - φ (h.step t 0)‖ := by
  have hi : Isometry h.algebra.subtype := fun _ _ => rfl
  rw [← map_one φ,← map_sub,← map_sub]
  refine (Comparisons.test_iff hi _ _).mp ?_ φ
  intro v
  change ‖(h.step t a).val v - (h.step t 0).val v‖ ≤ ‖v - (h.step t 0).val v‖
  rw [h.val ht,h.val ht]
  exact hD t ht a ha v

end Equations
end ChargeLimit.Heat
