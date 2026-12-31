import ChargeLimit.FullRead

/-! Finite linear combinations commute with continuation and the
distributional boundary, including tests without compact support in
the boundary assertion. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology SchwartzMap
namespace ChargeLimit.Ordered
variable {k : ℕ} {D : Data} {l : Fin k → Paper.Field} {f : 𝓢(Points k,ℂ)}

lemma project_integrable {F : ComplexPoints k → ℂ} (h : Provides D l F) (hf : TimeOrdered f) :
    Integrable (fun x => f x * factor l * F (euclidean x)) := by
  have hc : ContinuousOn (fun x => F (euclidean x)) (chamber k) :=
    h.1.continuousOn.comp euclidean_cont.continuousOn (fun y hy => (chamber_iff y).mp hy)
  apply Continuous.integrable_of_hasCompactSupport
  · refine continuous_iff_continuousAt.mpr fun y => ?_
    by_cases hy : y ∈ tsupport f
    · exact (f.continuous.continuousAt.mul continuousAt_const).mul
        (hc.continuousAt ((chamber_open _).mem_nhds (hf.2 hy)))
    · refine (continuousAt_const (y:=(0:ℂ))).congr ?_
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hy] with t ht
      simp [image_eq_zero_of_notMem_tsupport ht]
  · exact hf.1.mul_right.mul_right

variable {ι : Type} [Fintype ι] {R : ι → Data} {p : ι → ℂ}

structure Superposition (D : Data) (R : ι → Data) (p : ι → ℂ) : Prop where
  regular : ∀ i, Regular (R i)
  data : ∀ {k} (l : Fin k → Paper.Field) (f : 𝓢(Points k,ℂ)), TimeOrdered f →
    D.get l f = ∑ i, p i * (R i).get l f

namespace Superposition
variable (h : Superposition D R p)

def series (R : ι → Data) (p : ι → ℂ) (l : Fin k → Paper.Field) (z : ComplexPoints k) :=
  ∑ i, p i * (R i).extension l z

include h

lemma provides (l : Fin k → Paper.Field) : Provides D l (series R p l) := by
  refine ⟨DifferentiableOn.fun_sum (fun i _ =>
    ((h.regular i).provides l).1.const_mul (p i)),?_⟩
  intro f hf
  rw [h.data l f hf]
  have he (x : Points k) : f x * factor l * series R p l (euclidean x) =
      ∑ i, p i * (f x * factor l * (R i).extension l (euclidean x)) := by
    rw [series,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  unfold project
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ =>
    (project_integrable ((h.regular i).provides l) hf).const_mul (p i))]
  exact Finset.sum_congr rfl fun i _ => by
    rw [integral_const_mul,((h.regular i).provides l).2 f hf]
    rfl

lemma smeared (l : Fin k → Paper.Field) (g : Fin k → Test) {ε : ℝ} (he : 0 < ε) :
    Integrable (fun x : Points k => (∏ j, g j (x j)) * D.extension l (shifted ε x)) ∧
    D.smeared l g ε = ∑ i, p i * (R i).smeared l g ε := by
  let G (i : ι) (x : Points k) := (∏ j, g j (x j)) * (R i).extension l (shifted ε x)
  have hi (i : ι) : Integrable (fun x => p i * G i x) :=
    (((h.regular i).boundary l g).1 ε he).const_mul _
  have hx (x : Points k) : (∏ j, g j (x j)) * D.extension l (shifted ε x) =
      ∑ i, p i * G i x := by
    rw [(h.provides l).eq (shifted_inside he x),series,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by unfold G; ring)
  unfold Data.smeared
  simp_rw [hx]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  exact ⟨integrable_finsetSum _ (fun i _ => hi i),
    Finset.sum_congr rfl (fun _ _ => integral_const_mul _ _)⟩

lemma limit (l : Fin k → Paper.Field) (g : Fin k → Test) :
    Tendsto (D.smeared l g) (𝓝[>] 0)
      (𝓝 (∑ i, p i * (R i).moment (List.ofFn fun j => (l j,g j)))) := by
  have ht := tendsto_finsetSum Finset.univ
    (fun i _ => ((h.regular i).boundary l g).2.const_mul (p i))
  exact ht.congr' (eventually_mem_nhdsWithin.mono fun _ he => (h.smeared l g he).2.symm)

theorem moment (w : Physical.Word) : D.moment w = ∑ i, p i * (R i).moment w := by
  have he : (List.ofFn fun j => ((w.get j).1,(w.get j).2)) = w := List.ofFn_get w
  have ht := (h.limit (fun j => (w.get j).1) (fun j => (w.get j).2)).limUnder_eq
  rw [he] at ht
  exact ht

theorem regular_sum : Regular D where
  provides l := provides_congr l (h.provides l) (h.provides l).eq
  boundary l g := ⟨fun _ he => (h.smeared l g he).1,by rw [h.moment]; exact h.limit l g⟩

end Superposition
end ChargeLimit.Ordered
