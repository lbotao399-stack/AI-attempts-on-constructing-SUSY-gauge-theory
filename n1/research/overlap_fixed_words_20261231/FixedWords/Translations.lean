import FixedWords.Selection
import FixedWords.Mesh
import LatticeDag.Split.Fields.ATrans

/-! Mesh invariance at fixed period and translation of the point functions. LatticeDag.Split.Fields.ATrans, lines 20–40, 63–67 and 201–228. -/

noncomputable section

open Filter Topology GoT LatticeGap Function MeasureTheory
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact

namespace FixedWords

open LatticeDag.Split LatticeGap.Xi LatticeDag.Xi LatticeDag.FieldNodes
open scoped ContDiff

theorem mesh_shift {tr : Trajectory} {R : Renormalization tr} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes tr} (hA : Basis R z D)
    (hT : LatticeTranslation R) {k : ℕ} (V : Fin k → Label) (f : Fin k → Test) (v : E4) (h : Sp f) :
    ∀ᶠ i in atTop, Tendsto (fun N => R.corr i N V (fun j => shiftT v (f j)) - R.corr i N V f) atTop (𝓝 0) := by
  refine window_shift (multiA R) tr.a_pos tr.a_lim isOpen_univ Split.isOpen_ne (fun k V K hK _ hW => windows_A hA V hK fun i j l =>
    Set.disjoint_left.2 fun x hx hy => hW i j l (Set.mk_mem_prod hx hy) rfl) ?_ V f v h.1 (fun _ => Set.subset_univ _) (fun _ => Set.subset_univ _) ?_
  · intro k V K hK _
    choose ρ hρ using fun j => (hK j).isBounded.subset_closedBall 0
    obtain ⟨r, hr⟩ := (Set.finite_range ρ).bddAbove
    filter_upwards [tr.side_lim.eventually_ge_atTop (2 * r + 1)] with i hi
    have ins : ∀ j, ∀ x ∈ K j, ∀ μ, |x μ| < tr.side i / 2 := fun j x hx μ => by
      have h1 := mem_closedBall_zero_iff.1 (hρ j hx)
      have h2 := hr ⟨j, rfl⟩
      have h3 : |x μ| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x μ
      linarith
    exact Eventually.of_forall fun N d f h1 h2 => hT i N k V f d (fun j x hx => ins j x (h1 j hx)) fun j x hx => ins j x (h2 j hx)
  · intro i j l p hp e
    rw [tsupport_shiftT, tsupport_shiftT] at hp
    refine Set.disjoint_left.1 (h.2 i j l.ne) hp.1 ?_
    have := hp.2
    simp only [Set.mem_preimage, ← e] at this
    exact this

/-- The limit on words ordered in time is invariant under all translations. OA overlap_schedule_translations_dec26.md, Theorem (1). -/
theorem limit_shift {tr : Trajectory} {R : Renormalization tr} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes tr} (hA : Basis R z D)
    (hT : LatticeTranslation R) (s : Selection R) {k : ℕ} (V : Fin k → Label) {f : Fin k → Test} (h : TimeOrdered f) (v : E4) :
    s.S k V (fun j => shiftT v (f j)) = s.S k V f :=
  eq_of_tiny (iterLim_S s V (ordered_shift h v)) (iterLim_S s V h) ((Tiny.of_tendsto (mesh_shift hA hT V f v (sp_of_ordered h))).sub s.hp s.hc)

variable {P : Programme} {E : Euclid P}

/-- **`Translations`** from `PointFunctions`, the leaves of `Bounds.lean` and exact translations on the lattice. -/
theorem translations_A {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes P.tr} (hA : Basis P.R z D) (hT : LatticeTranslation P.R)
    (pt : PointFunctions P E) : Translations P E := by
  intro s k y x V hx
  have h := pt s
  have pre : ∀ k (x : Fin k → E4), Injective x → Injective fun j => x j + y := fun k x hx a b e => hx (add_right_cancel e)
  have cont : ∀ k, Continuous fun x : Fin k → E4 => fun j => x j + y := fun k => by fun_prop
  refine eq_of_ordered (G := fun k x => E.G s k fun j => x j + y) (o := E.o s) ⟨fun k V => ?_, fun k i j ij V x hx hV => ?_,
    fun k i j ij V x hx hV hV' => ?_⟩ (signed h) (fun k V x hx => ?_) k V x hx
  · refine (h.smooth k V).comp (t := {x | Injective x}) (f := fun x : Fin k → E4 => fun j => x j + y) ?_ fun x hx => pre k x hx
    exact (contDiff_pi.2 fun j => (contDiff_apply ℝ E4 j).add contDiff_const).contDiffOn
  · exact h.even k i j ij V _ (pre k x hx) hV
  · exact h.odd k i j ij V _ (pre k x hx) hV hV'
  · refine sub_eq_zero.1 (zero_of_ordered (g := fun x => E.G s k (fun j => x j + y) V - E.G s k x V) ?_ (fun f hf => ?_) hx)
    · refine ContinuousOn.sub ?_ (h.smooth k V).continuousOn
      exact (h.smooth k V).continuousOn.comp (cont k).continuousOn fun x hx => pre k x hx
    · have c1 : ContinuousOn (fun x : Fin k → E4 => E.G s k (fun j => x j + y) V) {x | Injective x} :=
        (h.smooth k V).continuousOn.comp (cont k).continuousOn fun x hx => pre k x hx
      simp only [sub_mul]
      rw [integral_sub (dens_int c1 (sp_of_ordered hf)) (dens_int (h.smooth k V).continuousOn (sp_of_ordered hf)), ← h.kernel k V f hf,
        ← limit_shift hA hT s V hf y, h.kernel k V _ (ordered_shift hf y), sub_eq_zero]
      refine Eq.trans ?_ (integral_add_right_eq_self (μ := (volume : Measure (Fin k → E4)))
        (fun x => E.G s k x V * ∏ j, shiftT y (f j) (x j)) (fun _ => y))
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [shiftT_apply, Pi.add_apply, add_sub_cancel_right]
      rfl

end FixedWords

#print axioms FixedWords.mesh_shift
#print axioms FixedWords.limit_shift
#print axioms FixedWords.translations_A
