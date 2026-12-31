import ChargeLimit.FormMotion
import ChargeLimit.FormUniform

/-! A matrix element has a derivative on the joint
charge domain even when neither argument has a strong
momentum derivative. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t r : ℝ}
variable {A B T U : D →ₗ[ℂ] D} {x y : D}
open Complex Physical Flux
variable {q : Action D} {χ : Fin 3} {i : Fin 2}

variable {C : Carrier G} {u v w z : C.H}
namespace Evolution
variable (V : Evolution C S) (b : Gaps.Calculus G S q χ) (p : Gaps.MatesOn G S q ⊤)
variable {μ : Fin 4}
open Gaps
variable {f g : Bool → Fin 2 → C.H}
include V b p

omit V in
lemma heated_core (ht : 0 < t) (v : C.H) :
    b.shifts.step C t 0 v ∈ C.smooth (q.lower 3) := by
  rw [Expression.intersection b p]
  intro A B a
  obtain ⟨L,_,he⟩ := a.heated b p C ht
  exact ⟨L v,he v⟩

lemma one_derivative (h : Joint C q u f) (hv : v ∈ C.smooth (q.lower 3))
    (hg : Joint C q (V.orbit μ v r) g) :
    HasDerivAt (fun s => ⟪u,V.orbit μ v s⟫_ℂ) (I * lowerForm f g μ) r := by
  let e := Expression.lower b.built μ
  let x : C.smooth (q.lower 3) := ⟨v,hv⟩
  let y : C.smooth (q.lower 3) := ⟨V.orbit μ v r,V.preserves b p hv _⟩
  have hd : HasDerivAt (V.orbit μ v) (I • V.orbit μ (b.P p C μ x) r) r :=
    V.orbit_derivative b p (e.value b p x) r
  have he : V.orbit μ (b.P p C μ x) r = (b.P p C μ y:C.H) :=
    e.linked_unique b p (V.translates b p (e.value b p x) _) (e.value b p y)
  have ha := ((hasDerivAt_const r u).inner ℂ hd)
  rw [inner_zero_left,add_zero,he,inner_smul_right,← h.left b p y hg] at ha
  exact ha

lemma damped_derivative (h : Joint C q u f) (ht : 0 < t)
    (hg : Joint C q (V.orbit μ v r) g) :
    HasDerivAt (fun s => ⟪u,V.orbit μ (b.shifts.step C t 0 v) s⟫_ℂ)
      (I * lowerForm f (fun o i => b.shifts.step C t 0 (g o i)) μ) r := by
  have he := hg.damped b p ht
  unfold orbit at he
  rw [V.heat_edge b ht] at he
  exact V.one_derivative b p h (heated_core b p ht v) he

theorem form_derivative (h : Joint C q u f) (k : Joint C q v g) (μ : Fin 4) :
    HasDerivAt (fun s => ⟪u,V.orbit μ v s⟫_ℂ) (I * lowerForm f g μ) 0 := by
  choose F hF using fun r : ℝ => V.form_invariant b p k (r • basis μ)
  have hm (r : ℝ) : quadratic (F r) ≤ quadratic g := (V.form_norm b p k _ (hF r)).le
  have hz : F 0 = g := Joint.unique b p (by
    simpa only [zero_smul,V.full.zero] using hF 0) k
  have hd := hasDerivAt_of_tendstoUniformly
    (f := fun t s => ⟪u,V.orbit μ (b.shifts.step C t 0 v) s⟫_ℂ)
    (g := fun s => ⟪u,V.orbit μ v s⟫_ℂ)
    (uniform_lower b.shifts f F _ hm μ)
    (eventually_mem_nhdsWithin.mono fun _ ht r => V.damped_derivative b p h ht (hF r))
    (fun r => (tendsto_const_nhds (x := u)).inner (𝕜 := ℂ)
      (((V.full.rep.op (r • basis μ)).continuous.tendsto v).comp
        (b.shifts.recovery C v))) 0
  rwa [hz] at hd

end Evolution
end ChargeLimit.Heat
