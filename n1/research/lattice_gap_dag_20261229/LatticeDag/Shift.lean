import LatticeDag.Bounds

/-!
# The subtracted scalar and translations

`D.z` is free data, so `GridTranslation D` cannot hold for every `D`. `ScalarTranslation D` is the exact condition on `D.z`. With it only the words
without subtraction have to be translated: the leaf is `GridTranslation D.raw`.
-/

namespace LatticeDag.BoundsSplit
open Filter Topology GoT LatticeGap Function MeasureTheory
open LatticeDag.Compact
open XuGap.ActualFiniteSU2OverlapU01
variable {tr : Trajectory}

/-- The vector of the coarse grid. -/
noncomputable def gridVec (D : Notes tr) (q : Fin 4 → ℤ) : E4 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ => D.a₀ * q μ

/-- The prescribed scalar does not change under translations by `a₀ ℤ⁴`, as long as the support stays inside the box. -/
def ScalarTranslation (D : Notes tr) : Prop :=
  ∀ᶠ i in atTop, ∀ V ∈ D.G, ∀ (δ : ℝ) (q : Fin 4 → ℤ), 0 < δ → ∀ᶠ N in atTop, ∀ f : Test,
    Inside tr i δ [(V, f)] → Inside tr i δ [shiftM (gridVec D q) (V, f)] →
      D.z i N V (shiftT (gridVec D q) f) = D.z i N V f

/-- The same notes without the subtraction. -/
def Notes.raw (D : Notes tr) : Notes tr := { D with z := 0 }

theorem wordVal_step (R : Renormalization tr) (z : ℕ → ℕ → Label → Test → ℂ) (i N : ℕ) (P : Mark → Prop) (σ : Mark → Mark)
    (H : ∀ w : Word, (∀ p ∈ w, P p) → wordVal R 0 i N (w.map σ) = wordVal R 0 i N w)
    (hz : ∀ p, P p → z i N (σ p).1 (σ p).2 = z i N p.1 p.2) (w : Word) (hw : ∀ p ∈ w, P p) :
    wordVal R z i N (w.map σ) = wordVal R z i N w := by
  let S : Mark → Config (tr.size i N) → Obs (tr.size i N) := fun p => R.smear i N p.1 p.2
  let e : Mark → ℂ := fun p => z i N p.1 p.2
  let C : Mark → Config (tr.size i N) → Obs (tr.size i N) := fun p => S p - e p • 1
  have hS : ∀ p, S p ∈ Compact.Good _ := fun p => good_smear R i N _ _
  have hC : ∀ p, C p ∈ Compact.Good _ := fun p => (Compact.Good _).sub_mem (hS p) ((Compact.Good _).smul_mem _ (good_const 1))
  have h0 : ∀ v : Word, wordVal R 0 i N v = expect (tr.β i N) (tr.m i N) (v.map S).prod := fun v => by
    unfold wordVal; congr 1; funext U; rw [list_eval]
    simp only [wordObs, S, Pi.zero_apply, map_zero, sub_zero]
  have h1 : ∀ v : Word, wordVal R z i N v = expect (tr.β i N) (tr.m i N) (v.map C).prod := fun v => by
    unfold wordVal; congr 1; funext U; rw [list_eval]
    simp only [wordObs, C, S, e, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, Algebra.algebraMap_eq_smul_one]
  have key : ∀ l u : Word, (∀ p ∈ u, P p) → (∀ p ∈ l, P p) →
      expect (tr.β i N) (tr.m i N) (((u.map σ).map S).prod * ((l.map σ).map C).prod) =
        expect (tr.β i N) (tr.m i N) ((u.map S).prod * (l.map C).prod) := by
    intro l
    induction l with
    | nil => intro u hu _; simpa only [List.map_nil, List.prod_nil, mul_one, ← h0] using H u hu
    | cons p l ih =>
      intro u hu hl
      have hp := hl p List.mem_cons_self
      have hl' : ∀ q ∈ l, P q := fun q hq => hl q (List.mem_cons_of_mem _ hq)
      have G : ∀ (v m : Word), (v.map S).prod * (m.map C).prod ∈ Compact.Good (tr.size i N) := fun v m =>
        good_mul (good_list _ fun x hx => by obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx; exact hS q)
          (good_list _ fun x hx => by obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx; exact hC q)
      have split : ∀ (v m : Word) (r : Mark), expect (tr.β i N) (tr.m i N) ((v.map S).prod * ((r :: m).map C).prod) =
          expect (tr.β i N) (tr.m i N) (((v ++ [r]).map S).prod * (m.map C).prod) -
            e r * expect (tr.β i N) (tr.m i N) ((v.map S).prod * (m.map C).prod) := fun v m r => by
        rw [← expect_sub _ _ (G _ _) (G _ _)]
        congr 1
        simp only [List.map_cons, List.prod_cons, List.map_append, List.map_nil, List.prod_append, List.prod_nil, mul_one, C,
          sub_mul, mul_sub, smul_mul_assoc, one_mul, mul_smul_comm, mul_assoc]
      have a := ih (u ++ [p]) (fun q hq => by
        rcases List.mem_append.1 hq with h | h
        · exact hu q h
        · rw [List.mem_singleton.1 h]; exact hp) hl'
      have b := ih u hu hl'
      rw [List.map_cons, split, split, b, ← a, show e (σ p) = e p from hz p hp, show (u ++ [p]).map σ = u.map σ ++ [σ p] by simp]
  have := key w [] (by simp) hw
  simpa only [List.map_nil, List.prod_nil, one_mul, ← h1] using this

/-- The condition on the scalar is enough: with it, only the words without subtraction must be translated. -/
theorem gridTranslation_of_raw {D : Notes tr} (h : GridTranslation D.raw) (hz : ScalarTranslation D) : GridTranslation D := by
  filter_upwards [h, hz] with i h hz 𝓥 δ q h𝓥 hδ
  have hz' : ∀ᶠ N in atTop, ∀ V ∈ 𝓥, ∀ f : Test, Inside tr i δ [(V, f)] → Inside tr i δ [shiftM (gridVec D q) (V, f)] →
      D.z i N V (shiftT (gridVec D q) f) = D.z i N V f :=
    (Filter.eventually_all_finset 𝓥).2 fun V hV => hz V (h𝓥 V hV) δ q hδ
  filter_upwards [h 𝓥 δ q h𝓥 hδ, hz'] with N h hz w hw h1 h2
  refine wordVal_step D.R D.z i N (fun p => p.1 ∈ 𝓥 ∧ Inside tr i δ [p] ∧ Inside tr i δ [shiftM (gridVec D q) p]) _ ?_ ?_ w ?_
  · intro v hv
    refine h v (fun p hp => (hv p hp).1) (fun p hp => (hv p hp).2.1 p List.mem_cons_self) fun p hp => ?_
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
    exact (hv r hr).2.2 _ List.mem_cons_self
  · rintro ⟨V, f⟩ ⟨a, b, c⟩; exact hz V a f b c
  · intro p hp
    refine ⟨hw p hp, fun r hr => ?_, fun r hr => ?_⟩
    · rw [List.mem_singleton.1 hr]; exact h1 p hp
    · rw [List.mem_singleton.1 hr]; exact h2 _ (List.mem_map_of_mem hp)

/-- The condition is also necessary where the vacuum integral is not 0. -/
theorem scalarTranslation_of_grid {D : Notes tr} (hv : ∀ᶠ i in atTop, ∀ᶠ N in atTop, vac (massless tr) i N ≠ 0)
    (h0 : GridTranslation D.raw) (h : GridTranslation D) : ScalarTranslation D := by
  filter_upwards [hv, h0, h] with i hv h0 h V hV δ q hδ
  filter_upwards [hv, h0 {V} δ q (by simpa using hV) hδ, h {V} δ q (by simpa using hV) hδ] with N hv h0 h f a b
  have one : ∀ (z : ℕ → ℕ → Label → Test → ℂ) (g : Test), wordVal D.R z i N [(V, g)] =
      wordVal D.R 0 i N [(V, g)] - z i N V g := fun z g => by
    have h1 : expect ((massless tr).β i N) ((massless tr).m i N) (1 : Config ((massless tr).size i N) → Obs ((massless tr).size i N)) = 1 := by
      have : wordVal D.R z i N [] = vac (massless tr) i N / vac (massless tr) i N := by
        unfold wordVal expect wordObs vac
        simp only [List.map_nil, List.prod_nil, berezin_one]
        rfl
      rw [div_self hv] at this
      simpa [wordVal, wordObs] using this
    have := expect_sub ((massless tr).β i N) ((massless tr).m i N) (good_smear D.R i N V g) (good_const 1) (z i N V g)
    have e1 : wordVal D.R z i N [(V, g)] = expect ((massless tr).β i N) ((massless tr).m i N) (D.R.smear i N V g - z i N V g • 1) := by
      unfold wordVal; congr 1; funext U
      simp only [wordObs, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, Algebra.algebraMap_eq_smul_one]
    have e2 : wordVal D.R 0 i N [(V, g)] = expect ((massless tr).β i N) ((massless tr).m i N) (D.R.smear i N V g) := by
      unfold wordVal; congr 1; funext U
      simp only [wordObs, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Pi.zero_apply, map_zero, sub_zero]
    rw [e1, e2]
    refine this.trans ?_
    refine congrArg _ ((congrArg (fun t => z i N V g * t) h1).trans (mul_one _))
  have x := h0 [(V, f)] (by simp) a b
  have y := h [(V, f)] (by simp) a b
  change wordVal D.R 0 i N [(V, shiftT (gridVec D q) f)] = wordVal D.R 0 i N [(V, f)] at x
  change wordVal D.R D.z i N [(V, shiftT (gridVec D q) f)] = wordVal D.R D.z i N [(V, f)] at y
  rw [one D.z, one D.z, x] at y
  exact sub_right_injective y
end LatticeDag.BoundsSplit
