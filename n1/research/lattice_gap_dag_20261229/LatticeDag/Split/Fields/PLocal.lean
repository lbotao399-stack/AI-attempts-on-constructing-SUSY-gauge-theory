import LatticeDag.Split.Fields.Translate

/-!
# The clauses `translate` and `period` of `PeriodicLocal`
-/

noncomputable section
namespace LatticeDag.Split
open Filter Topology Function GoT LatticeGap LatticeGap.Xi Xi Compact BoundsSplit
open scoped ContDiff

variable {P : Programme}

/-- **Leaf, routine.** Finite lattice, true for all data. Move all fields of a word of P by one vector of the mesh, and each field by its own periods. As
long as the supports stay in the cube, nothing changes. Proof: change of variables in the finite integral (`LatticeMove.wordVal_seam` of upstream's #1832 does
it for A). For P a passage through the seam rotates the color by a constant matrix, and the polynomials are gauge invariant (`Renormalization.ren_dim`). The
condition on `side` says that the cube lies in the box of A, for the mean value in A that is subtracted.
[MG gap_periodic_functional_dec27.md §3, l.319-326; OA overlap_schedule_translations_dec26.md §1 (3)] -/
def TorusTranslation (X : Auxiliary P) : Prop :=
  ∀ i N, 2 * X.d ≤ P.tr.side i → ∀ (k : ℕ) (V : Fin k → Label) (f : Fin k → Test) (d : Fin 4 → ℤ) (n : Fin k → Fin 4 → ℤ),
    (∀ j, tsupport (f j) ⊆ cube X.d) → (∀ j, tsupport (shiftT (meshVec (P.tr.a N) d + meshVec X.d (n j)) (f j)) ⊆ cube X.d) →
      X.corr i N (List.ofFn fun j => (V j, shiftT (meshVec (P.tr.a N) d + meshVec X.d (n j)) (f j))) =
        X.corr i N (List.ofFn fun j => (V j, f j))

theorem Tiny.of_tendsto {F : ℕ → ℕ → ℂ} (h : ∀ᶠ i in atTop, Tendsto (F i) atTop (𝓝 0)) : Tiny F := fun _ hε =>
  h.mono fun _ hi => (tendsto_zero_iff_norm_tendsto_zero.1 hi).eventually_lt_const hε

theorem meshVec_zero (a : ℝ) : meshVec a 0 = 0 := by ext μ; simp [meshVec]

theorem corr_shift_limit {X : Auxiliary P} (hP : PeriodicEstimate X) (hT : TorusTranslation X) {k : ℕ} (V : Fin k → Label) (f : Fin k → Test)
    (v : E4) (h : SepP X.d (List.ofFn f)) (h' : SepP X.d (List.ofFn fun j => shiftT v (f j))) :
    ∀ᶠ i in atTop, Tendsto (fun N => famP X i N k V (fun j => shiftT v (f j)) - famP X i N k V f) atTop (𝓝 0) := by
  rw [sepP_ofFn] at h h'
  refine shift_limit (multiP X) P.tr.a_pos P.tr.a_lim (isOpen_cube X.d) (isOpen_apart X.d_pos) (fun k V K hK hO hW => boundP hP V hK hO hW) ?_
    V f v h.1 h.2.1 h'.2.1 h'.2.2
  intro k V K hK hO
  filter_upwards [P.tr.side_lim.eventually_ge_atTop (2 * X.d)] with i hi
  refine Eventually.of_forall fun N d f h1 h2 => ?_
  have := hT i N hi k V f d (fun _ => 0) (fun j => (h1 j).trans (hO j)) (fun j => by rw [meshVec_zero, add_zero]; exact (h2 j).trans (hO j))
  simpa only [meshVec_zero, add_zero] using this

/-- **`PeriodicLocal.translate`**, from the estimate for P. The premise on the vacuum energy and `Converges` are not used. -/
theorem translate {X : Auxiliary P} (hP : PeriodicEstimate X) (hT : TorusTranslation X) (s : Selection P.R) {q e : ℕ → ℕ} (hq : StrictMono q)
    (he : StrictMono e) (v : E4) (l l' : Word Label) (hl : List.Forall₂ (fun p q => q.1 = p.1 ∧ ∀ x, q.2 (x + v) = p.2 x) l l')
    (h : SepP X.d (tests l)) (h' : SepP X.d (tests l')) :
    Tiny fun i N => X.corr (s.p (q i)) (s.c (e N)) l' - X.corr (s.p (q i)) (s.c (e N)) l := by
  obtain ⟨k, w, rfl⟩ : ∃ (k : ℕ) (w : Fin k → Label × Test), l = List.ofFn w := ⟨_, l.get, (List.ofFn_get l).symm⟩
  obtain ⟨w', rfl, hw⟩ := forall₂_fn w l' hl
  have e1 : w' = fun j => ((w j).1, shiftT v (w j).2) := by
    funext j
    refine Prod.ext (hw j).1 ?_
    ext x
    rw [shiftT_apply]
    have := (hw j).2 (x - v)
    rwa [sub_add_cancel] at this
  subst e1
  rw [tests, List.map_ofFn] at h h'
  exact (Tiny.of_tendsto (corr_shift_limit hP hT (fun j => (w j).1) _ v h h')).sub (s.hp.comp hq) (s.hc.comp he)

/-- **`PeriodicLocal.period`** holds on each lattice. No estimate is needed. -/
theorem period {X : Auxiliary P} (hT : TorusTranslation X) {i N : ℕ} (hi : 2 * X.d ≤ P.tr.side i) (l₁ l₂ : Word Label) (V : Label) (f f' : Test)
    (m : Fin 4 → ℤ) (v : E4) (hv : ∀ μ, v μ = X.d * m μ) (hf : ∀ x, f' (x + v) = f x) (h : SepP X.d (tests (l₁ ++ (V, f) :: l₂)))
    (h' : SepP X.d (tests (l₁ ++ (V, f') :: l₂))) : X.corr i N (l₁ ++ (V, f') :: l₂) = X.corr i N (l₁ ++ (V, f) :: l₂) := by
  classical
  have ev : v = meshVec X.d m := by ext μ; exact hv μ
  have ef : f' = shiftT v f := by
    ext x; rw [shiftT_apply]; have := hf (x - v); rwa [sub_add_cancel] at this
  obtain ⟨k, j, w, hw⟩ := split1 l₁ l₂ ((V, f) : Label × Test)
  have h1 := hw (V, f)
  have h2 := hw (V, f')
  rw [h1] at h ⊢
  rw [h2] at h' ⊢
  rw [tests, List.map_ofFn, sepP_ofFn] at h h'
  have z : shiftT 0 = id := funext shiftT_zero
  have := hT i N hi k (fun a => (update w j (V, f) a).1) (fun a => (update w j (V, f) a).2) 0 (fun a => if a = j then m else 0) h.2.1 fun a => ?_
  · refine Eq.trans ?_ this
    congr 2
    funext a
    by_cases c : a = j
    · subst c; simp [meshVec_zero, ← ev, ef]
    · simp [c, meshVec_zero, z]
  · have := h'.2.1 a
    by_cases c : a = j
    · subst c; simpa [meshVec_zero, ← ev, ← ef] using this
    · simpa [c, meshVec_zero, z] using this

/-- `PeriodicLocal` from the estimate, the finite-lattice identity and its clause on derivatives. -/
theorem periodicLocal {E : FieldNodes.Euclid P} {X : Auxiliary P} (hP : PeriodicEstimate X) (hT : TorusTranslation X)
    (der : SeparatedWords P E → FieldNodes.Derivatives P E → MassZero X → NullInP X → ∀ (s : Selection P.R) (q e : ℕ → ℕ), EnergyZero (P.limit s).T → StrictMono q → StrictMono e → Converges X s q e →
      ∀ (l₁ l₂ : Word Label) (V : Label) (μ : Fin 4) (f : Test), SepP X.d (tests (l₁ ++ (V, f) :: l₂)) →
        Tiny fun i N => X.corr (s.p (q i)) (s.c (e N)) (l₁ ++ ((E.o s).der μ V, f) :: l₂) +
          X.corr (s.p (q i)) (s.c (e N)) (l₁ ++ (V, partialT μ f) :: l₂)) : PeriodicLocal X E where
  der := der
  translate s q e _ hq he _ v l l' hl h h' := translate hP hT s hq he v l l' hl h h'
  period s q e _ hq he _ l₁ l₂ V f f' m v hv hf h h' := by
    refine Tiny.of_tendsto ?_
    filter_upwards [((P.tr.side_lim.comp s.hp.tendsto_atTop).comp hq.tendsto_atTop).eventually_ge_atTop (2 * X.d)] with i hi
    simp only [period hT hi l₁ l₂ V f f' m v hv hf h h', sub_self]
    exact tendsto_const_nhds

end LatticeDag.Split
