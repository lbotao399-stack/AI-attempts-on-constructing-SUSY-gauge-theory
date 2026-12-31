import ChargeLimit.BoundaryForms

/-! A pointwise boundary limit on the full test space remains valid
when finitely many slots move continuously. We do not assume uniform
convergence on test families as an additional axiom. -/
noncomputable section
open Paper MeasureTheory Filter
open scoped Topology
namespace ChargeLimit.Ordered

def VectorForm {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (F : Test → H) : Prop := ∃ L : Test →L[ℂ] H, ⇑L = F

theorem VectorForm.seq {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {A : ℕ → Test → H} {F : Test → H}
    (ha : ∀ n, VectorForm (A n)) (hf : ∀ f, Tendsto (fun n => A n f) atTop (𝓝 (F f)))
    {u : ℕ → Test} {v : Test} (hu : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun n => A n (u n)) atTop (𝓝 (F v)) := by
  letI : BaireSpace Test := test_baire
  choose L he using ha
  have hc (f : Test) : Tendsto (fun n => L n f) atTop (𝓝 (F f)) := by
    simp only [he]
    exact hf f
  have hb := PolynormableSpace.banach_steinhaus (𝓕:=L)
    (fun f => (hc f).isVonNBounded_range ℂ)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨U,hU,hd⟩ := Metric.equicontinuousAt_iff_pair.mp (hb.equicontinuous v) (ε/2) (half_pos hε)
  filter_upwards [hu hU,Metric.tendsto_nhds.mp (hf v) (ε/2) (half_pos hε)] with n hn h
  have hs := hd _ hn _ (mem_of_mem_nhds hU) n
  simp only [Function.comp_apply,he] at hs
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hs h).trans_eq (add_halves ε))

theorem IsForm.moving {α : Type*} {l : Filter α} [l.IsCountablyGenerated] {A : α → Test → ℂ}
    {F : Test → ℂ} (ha : ∀ᶠ n in l, IsForm (A n))
    (hf : ∀ f, Tendsto (fun n => A n f) l (𝓝 (F f)))
    {u : α → Test} {v : Test} (hu : Tendsto u l (𝓝 v)) :
    Tendsto (fun n => A n (u n)) l (𝓝 (F v)) := by
  classical
  rw [tendsto_iff_seq_tendsto]
  intro a h
  let B : ℕ → Test → ℂ := fun n => if IsForm (A (a n)) then A (a n) else 0
  have he : B =ᶠ[atTop] (A ∘ a) :=
    (h.eventually ha).mono fun _ hn => if_pos hn
  have hb (n) : IsForm (B n) := by
    unfold B
    split
    · assumption
    · exact ⟨0,rfl⟩
  have hF (f) : Tendsto (fun n => B n f) atTop (𝓝 (F f)) :=
    ((hf f).comp h).congr' (he.mono fun _ hn => congrFun hn.symm f)
  exact (VectorForm.seq (A:=B) hb hF (hu.comp h)).congr' (he.mono fun n hn => congrFun hn (u (a n)))

variable {D : Data} {k : ℕ} {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {ε : α → ℝ} (r : Regular D) (a : Fin k → Paper.Field)

def values (D : Data) (a : Fin k → Paper.Field) (f : Fin k → Test) :=
  D.moment (List.ofFn fun j => (a j,f j))

include r in
theorem Regular.moving (hε : Tendsto ε l (𝓝[>] 0)) (u : α → Fin k → Test) (v : Fin k → Test)
    (hu : ∀ i, Tendsto (fun b => u b i) l (𝓝 (v i))) :
    Tendsto (fun b => D.smeared a (u b) (ε b)) l (𝓝 (values D a v)) := by
  suffices ∀ s : Finset (Fin k), (∀ b i, i ∉ s → u b i = v i) →
      Tendsto (fun b => D.smeared a (u b) (ε b)) l (𝓝 (values D a v)) from
    this Finset.univ (by simp)
  intro s
  induction s using Finset.induction_on generalizing u v with
  | empty =>
    intro he
    have hh : u = fun _ => v := funext fun b => funext fun i => he b i (by simp)
    rw [hh]
    exact ((r.boundary a v).2).comp hε
  | @insert j s _ ih =>
    intro he
    let A := fun b g => D.smeared a (Function.update (u b) j g) (ε b)
    let F := fun g => values D a (Function.update v j g)
    have ha : ∀ᶠ b in l, IsForm (A b) :=
      (hε.eventually self_mem_nhdsWithin).mono fun b hb =>
        r.height_form a (u b) j (ε b) hb
    have hf (g) : Tendsto (fun b => A b g) l (𝓝 (F g)) := by
      apply ih (fun b => Function.update (u b) j g) (Function.update v j g)
      · intro i
        by_cases e : i = j
        · subst i; simp [tendsto_const_nhds]
        · simpa only [Function.update_of_ne e] using hu i
      · intro b i hi
        by_cases e : i = j
        · subst i; simp
        · simpa only [Function.update_of_ne e] using he b i (by simp [hi,e])
    simpa only [A,F,Function.update_eq_self] using IsForm.moving ha hf (hu j)

end ChargeLimit.Ordered
