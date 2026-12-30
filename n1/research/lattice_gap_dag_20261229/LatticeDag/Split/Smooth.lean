import LatticeDag.Split.Fields.Assemble2

/-!
# The functions `G` of the words are determined only if they are smooth

`SeparatedWordsO` is about integrals, so it does not see the values of `G` on a set of measure zero. A leaf that is asked for every `G` with `SeparatedWordsO` alone is false (`not_derivatives`).
With `SmoothPoints` the functions are determined at pairwise different points (`points_unique`), and no leaf uses other points.
-/

noncomputable section
namespace LatticeDag.Construct
open Filter Topology Function MeasureTheory GoT LatticeGap LatticeGap.Xi FieldNodes Split

variable {P : Programme} {R' : Renormalization P.tr} {o : Selection P.R → Ops}

theorem points_unique {G G' : Selection P.R → Points} (h : Ordered.SeparatedWordsO P R' ⟨o, G⟩) (h' : Ordered.SeparatedWordsO P R' ⟨o, G'⟩)
    (m : SmoothPoints (P := P) ⟨o, G⟩) (m' : SmoothPoints (P := P) ⟨o, G'⟩) (s) (k : ℕ) (V : Fin k → Label) {x : Fin k → E4} (hx : Injective x) :
    G s k x V = G' s k x V := by
  have c := (m s k V).continuousOn
  have c' := (m' s k V).continuousOn
  refine sub_eq_zero.1 (zero_of_sep (g := fun y => G s k y V - G' s k y V) (c.sub c') (fun f hf => ?_) hx)
  simp only [sub_mul]
  rw [integral_sub (dens_int' c hf fun y hy => _root_.LatticeDag.Xi.box_inj hf hy) (dens_int' c' hf fun y hy => _root_.LatticeDag.Xi.box_inj hf hy), sub_eq_zero]
  exact const_eq (h s k V f hf) (h' s k V f hf)

/-- `G`, changed at one point. -/
def bump (f : Module.Dual ℂ Label) (G : Selection P.R → Points) : Selection P.R → Points := fun s k x =>
  open Classical in G s k x + if k = 1 ∧ x = 0 then (MultilinearMap.mkPiAlgebra ℂ (Fin k) ℂ).compLinearMap (fun _ => f) else 0

/-- Without `SmoothPoints` a leaf cannot be asked for every `G`: `Derivatives` fails for some of them. -/
theorem not_derivatives {G : Selection P.R → Points} (h : Ordered.SeparatedWordsO P R' ⟨o, G⟩) (d : Derivatives P ⟨o, G⟩) (s : Selection P.R) {V : Label} (hV : V ≠ 0) :
    ∃ G', Ordered.SeparatedWordsO P R' ⟨o, G'⟩ ∧ ¬Derivatives P ⟨o, G'⟩ := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual ℂ Label, f V ≠ 0 := by
    by_contra c; push_neg at c; exact hV ((Module.forall_dual_apply_eq_zero_iff ℂ V).1 c)
  refine ⟨bump f G, fun s k V g hg => ?_, fun d' => ?_⟩
  · have e : (∫ x : Fin k → E4, bump f G s k x V * ∏ j, g j (x j)) = ∫ x : Fin k → E4, G s k x V * ∏ j, g j (x j) := by
      by_cases hk : k = 1
      · subst hk
        haveI : NoAtoms (volume : Measure (Fin 1 → E4)) := Measure.pi_noAtoms (0 : Fin 1)
        have z : (volume : Measure (Fin 1 → E4)) {0} = 0 := measure_singleton _
        refine integral_congr_ae ?_
        filter_upwards [compl_mem_ae_iff.2 z] with x hx
        have : ¬(x = 0) := hx
        simp [bump, this]
      · simp [bump, hk]
    have := h s k V g hg
    simpa only [e] using this
  · have i : Injective (0 : Fin 1 → E4) := injective_of_subsingleton _
    have a := (d s 1 0 (fun _ => V) 0 0 i).continuousAt
    have b := (d' s 1 0 (fun _ => V) 0 0 i).continuousAt
    have c := (b.sub a).tendsto
    have z : ∀ t : ℝ, t ≠ 0 → update (0 : Fin 1 → E4) 0 ((0 : Fin 1 → E4) 0 + t • EuclideanSpace.single 0 (1 : ℝ)) ≠ 0 := fun t ht e => by
      have := congrFun (congrFun e 0) 0
      simp at this; exact ht this
    have c1 := c.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have c2 : Tendsto (fun _ : ℝ => (0 : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝 (f V)) := by
      refine (c1.congr' ?_).trans (le_of_eq ?_)
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have := z t ht
        simp only [bump, this, and_false, if_false, add_zero, sub_self]
      · simp [bump]
    exact hf (tendsto_nhds_unique c2 tendsto_const_nhds)

end LatticeDag.Construct
