import ChargeLimit.ScalarLimits

/-! A check independent of the finite positivity proof in Paper.Step03.
The order-zero limit itself forces non-vanishing of the denominators
eventually. At no point do we discard a sign or an orientation. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology SchwartzMap
namespace ChargeLimit.Ordered
open Physical

def emptyLabels : Fin 0 → Paper.Field := Fin.elim0
def emptyTests : Fin 0 → Test := Fin.elim0

def blank : 𝓢(Points 0,ℂ) :=
  ((unitBump (Points 0)).hasCompactSupport.comp_left (g:=Complex.ofReal) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (unitBump (Points 0)).contDiff)

lemma blank_ordered : TimeOrdered blank :=
  ⟨((unitBump (Points 0)).hasCompactSupport.comp_left (g:=Complex.ofReal) (by simp)),
    fun _ _ i => Fin.elim0 i⟩

lemma blank_one (x : Points 0) : blank x = 1 := by
  change ((unitBump (Points 0)) x:ℂ) = 1
  rw [Subsingleton.elim x 0,ContDiffBump.one_of_mem_closedBall,Complex.ofReal_one]
  exact Metric.mem_closedBall_self (unitBump (Points 0)).rIn_pos.le

lemma empty_value {D : Data} (r : Regular D) : D.get emptyLabels blank = D.moment [] := by
  have he (ε : ℝ) : D.smeared emptyLabels emptyTests ε = D.get emptyLabels blank := by
    rw [(r.provides emptyLabels).2 blank blank_ordered,Data.smeared,project]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [blank_one,Subsingleton.elim (shifted ε x) (euclidean x)]
    simp [factor]
  have ht := (r.boundary emptyLabels emptyTests).2
  rw [funext he,List.ofFn_zero] at ht
  exact tendsto_nhds_unique tendsto_const_nhds ht

namespace Regulators
variable (L : Regulators)

def denominator (n : ℕ) := latticeIntegral (N:=L.N n) (L.β n) L.c (fun _ => 1)

lemma order_zero (n : ℕ) :
    latticeCorrelation (N:=L.N n) (L.a n) (L.β n) L.c (L.Z n) emptyLabels blank =
      L.denominator n / L.denominator n := by
  simp only [latticeCorrelation,List.ofFn_zero,List.prod_nil,blank_one,mul_zero,pow_zero,one_mul]
  rw [Fintype.sum_unique]
  rfl

end Regulators

variable {L : Regulators} {S : Type} [MeasurableSpace S] {P : Measure S} {D : S → Data}

theorem SignedLimits.eventually_normalized (h : SignedLimits L P D)
    (hs : ∀ᵐ s ∂P, BasicData (D s)) : ∀ᶠ n in atTop, L.denominator n ≠ 0 := by
  haveI := h.probability
  have hm : (∫ s, (D s).get emptyLabels blank ∂P) = 1 := by
    have he : (fun s => (D s).get emptyLabels blank) =ᵐ[P] fun _ => (1:ℂ) :=
      hs.mono fun _ hb => (empty_value hb.regular).trans hb.numbers.unit
    rw [integral_congr_ae he]
    simp
  have ht := (h.limits emptyLabels blank blank_ordered).2
  rw [hm] at ht
  filter_upwards [ht.eventually (isOpen_ne.mem_nhds one_ne_zero)] with n hn
  intro hz
  exact hn (by rw [L.order_zero,hz,div_zero])

end ChargeLimit.Ordered
