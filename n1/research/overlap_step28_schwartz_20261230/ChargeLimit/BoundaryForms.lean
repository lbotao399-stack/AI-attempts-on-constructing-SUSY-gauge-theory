import ChargeLimit.ScalarForms
import ChargeLimit.WordPairing

/-! Weak temperedness and linearity are consequences of the scalar
boundary test. The estimates at a fixed positive tube height are local.
We take pointwise limits on the full Schwartz space twice. -/
noncomputable section
open Paper MeasureTheory Filter
open scoped Topology
namespace ChargeLimit.Ordered
open Physical

variable {D : Data} {k : ℕ} (r : Regular D)

lemma insert_factor (i : Fin k) (h : Fin k → Test) (f : Test) (x : Points k) :
    (∏ j, Function.update h i f j (x j)) =
      f (x i) * ∏ j ∈ Finset.univ.erase i, h j (x j) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),Function.update_self]
  refine congrArg _ (Finset.prod_congr rfl ?_)
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

include r

lemma Regular.height_form (l : Fin k → Paper.Field) (h : Fin k → Test) (i : Fin k)
    (ε : ℝ) (he : 0 < ε) : IsForm (fun f => D.smeared l (Function.update h i f) ε) := by
  let A := fun x : Points k =>
    (∏ j ∈ Finset.univ.erase i, h j (x j)) * D.extension l (shifted ε x)
  have hs : Continuous (shifted (k:=k) ε) := by
    unfold shifted
    exact continuous_pi fun j => continuous_pi fun μ =>
      (Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) μ).comp
        (continuous_apply j))).sub continuous_const
  have hc : Continuous A :=
    (continuous_finsetProd _ fun j _ => (h j).continuous.comp (continuous_apply j)).mul
      ((r.provides l).1.continuousOn.comp_continuous hs (shifted_inside he))
  have hi (f : Test) := (r.boundary l (Function.update h i f)).1 ε he
  simp_rw [insert_factor,mul_assoc] at hi
  simp_rw [Data.smeared,insert_factor,mul_assoc]
  exact IsForm.integral i hc hi

lemma Regular.slot (l : Fin k → Paper.Field) (h : Fin k → Test) (i : Fin k) :
    IsForm fun f => D.moment (List.ofFn fun j => (l j,Function.update h i f j)) := by
  refine IsForm.limit (l:=atTop) (fun n => r.height_form l h i (node n) (node_pos n)) ?_
  exact fun f => ((r.boundary l (Function.update h i f)).2).comp node_tendsto

omit r in
lemma split_word (u v : Word) (b : Paper.Field) :
    ∃ (k : ℕ) (l : Fin k → Paper.Field) (h : Fin k → Test) (i : Fin k),
      ∀ f, (List.ofFn fun j => (l j,Function.update h i f j)) = u ++ (b,f)::v := by
  induction u with
  | nil =>
    refine ⟨v.length+1,Fin.cons b (fun i => (v.get i).1),
      Fin.cons 0 (fun i => (v.get i).2),0,?_⟩
    intro f
    simp [List.ofFn_succ]
  | cons e u ih =>
    obtain ⟨n,l,h,i,hh⟩ := ih
    refine ⟨n+1,Fin.cons e.1 l,Fin.cons e.2 h,i.succ,?_⟩
    intro f
    have he (j : Fin n) :
        Function.update (Fin.cons e.2 h : Fin (n+1) → Test) i.succ f j.succ = Function.update h i f j := by
      by_cases hj : j = i
      · subst j; simp
      · simp [Function.update_of_ne,hj]
    simp only [List.ofFn_succ,Fin.cons_zero,Function.update_of_ne (Fin.succ_ne_zero i).symm,
      he,Fin.cons_succ,hh,Prod.mk.eta,List.cons_append]

theorem Regular.word_form (b : Paper.Field) (u v : Word) :
    IsForm fun f => D.moment (u ++ (b,f)::v) := by
  obtain ⟨n,l,h,i,he⟩ := split_word u v b
  simpa only [he] using r.slot l h i

theorem Regular.entry_form (b : Paper.Field) (u v : Word) :
    IsForm fun f => GNS.entry D.moment u ((b,f)::v) := by
  suffices ∀ t : Word, IsForm fun f => GNS.entry D.moment u (t ++ (b,f)::v) from this []
  induction u with
  | nil => exact fun t => r.word_form b t v
  | cons e u ih =>
    rcases e with ⟨a,g⟩
    intro t
    simp only [GNS.entry]
    exact IsForm.sum (fun j => ih ((j,mirror g)::t)) (conjugation a)

end ChargeLimit.Ordered
