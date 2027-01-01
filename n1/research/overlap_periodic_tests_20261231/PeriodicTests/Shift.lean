import PeriodicTests.Readings
import FixedWords.Mesh
import LatticeDag.Split.Fields.PLocal

/-! Real translations as in Split.Fields.PLocal, this time with no prescribed order for P. -/

noncomputable section
open Filter Topology Function GoT LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.Split LatticeDag.ChargeWitness
namespace PeriodicTests

open FixedWords LatticeDag.Xi LatticeDag.Compact LatticeDag.BoundsSplit

variable {P : Programme}

theorem shift_tests {X : Auxiliary P} (hP : Pointwise X) (hT : TorusTranslation X) {k : ℕ} (V : Fin k → Label) (f : Fin k → Test)
    (v : E4) (h : SepP X.d (List.ofFn f)) (h' : SepP X.d (List.ofFn fun j => shiftT v (f j))) :
    ∀ᶠ i in atTop, Tendsto (fun N => famP X i N k V (fun j => shiftT v (f j)) - famP X i N k V f) atTop (𝓝 0) := by
  rw [sepP_ofFn] at h h'
  refine window_shift (multiP X) P.tr.a_pos P.tr.a_lim (isOpen_cube X.d) (isOpen_apart X.d_pos) (fun k V K hK hO hW => separated_windows hP V hK hO hW) ?_
    V f v h.1 h.2.1 h'.2.1 h'.2.2
  intro k V K hK hO
  filter_upwards [P.tr.side_lim.eventually_ge_atTop (2 * X.d)] with i hi
  refine Eventually.of_forall fun N d f h1 h2 => ?_
  have := hT i N hi k V f d (fun _ => 0) (fun j => (h1 j).trans (hO j)) (fun j => by rw [meshVec_zero, add_zero]; exact (h2 j).trans (hO j))
  simpa only [meshVec_zero, add_zero] using this

/-- **`PeriodicLocal.translate`**, from the estimate for P. The premise on the vacuum energy and `Converges` are not used. -/
theorem translate_tests {X : Auxiliary P} (hP : Pointwise X) (hT : TorusTranslation X) (s : Selection P.R) {q e : ℕ → ℕ} (hq : StrictMono q)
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
  exact (Tiny.of_tendsto (shift_tests hP hT (fun j => (w j).1) _ v h h')).sub (s.hp.comp hq) (s.hc.comp he)

theorem local_tests {E : FieldNodes.Euclid P} {X : Auxiliary P} (hP : Pointwise X) (hT : TorusTranslation X)
    (der : SeparatedWords P E → FieldNodes.Derivatives P E → MassZero X → NullInP X → ∀ (s : Selection P.R) (q e : ℕ → ℕ), EnergyZero (P.limit s).T → StrictMono q → StrictMono e → Converges X s q e →
      ∀ (l₁ l₂ : Word Label) (V : Label) (μ : Fin 4) (f : Test), SepP X.d (tests (l₁ ++ (V, f) :: l₂)) →
        Tiny fun i N => X.corr (s.p (q i)) (s.c (e N)) (l₁ ++ ((E.o s).der μ V, f) :: l₂) +
          X.corr (s.p (q i)) (s.c (e N)) (l₁ ++ (V, partialT μ f) :: l₂)) : PeriodicLocal X E where
  der := der
  translate s q e _ hq he _ v l l' hl h h' := translate_tests hP hT s hq he v l l' hl h h'
  period s q e _ hq he _ l₁ l₂ V f f' m v hv hf h h' := by
    refine Tiny.of_tendsto ?_
    filter_upwards [((P.tr.side_lim.comp s.hp.tendsto_atTop).comp hq.tendsto_atTop).eventually_ge_atTop (2 * X.d)] with i hi
    simp only [period hT hi l₁ l₂ V f f' m v hv hf h h', sub_self]
    exact tendsto_const_nhds

end PeriodicTests

#print axioms PeriodicTests.shift_tests
#print axioms PeriodicTests.translate_tests
#print axioms PeriodicTests.local_tests
