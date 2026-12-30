import LatticeDag.Shift

/-!
# Translations across the seam

`GridTranslation` moves words that stay in the box before and after. The chessboard inequality on the torus needs more: it cuts the torus into
cells, reflects in the walls of any cell, and so moves the cells cyclically. A cell that leaves the box on one side comes back on the other side.
The gluino is antiperiodic, so a field of odd parity gets a sign each time.

`SeamTranslation` is this statement. It contains `GridTranslation` (`gridTranslation_of_seam`). As there, only the words without subtraction
are a leaf, `SeamTranslation D.raw`; `seamTranslation_of_raw` adds the scalar.
-/

namespace LatticeDag.BoundsSplit
open Filter Topology GoT LatticeGap Function MeasureTheory
open LatticeDag.Compact
open XuGap.ActualFiniteSU2OverlapU01
variable {tr : Trajectory}

/-- The common vector `a₀ q` and `n` periods. -/
noncomputable def wrapVec (D : Notes tr) (i : ℕ) (q n : Fin 4 → ℤ) : E4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ => D.a₀ * q μ + tr.side i * n μ

/-- A field, moved by the common vector and by its own number of periods. -/
noncomputable def wrap (D : Notes tr) (i : ℕ) (q : Fin 4 → ℤ) (s : Mark × (Fin 4 → ℤ)) : Mark := shiftM (wrapVec D i q s.2) s.1

/-- The sign of a field of parity `p` that crosses the seam `n μ` times in each direction. -/
def seamSign (p : ZMod 2) (n : Fin 4 → ℤ) : ℂ := if p = 0 ∨ Even (∑ μ, n μ) then 1 else -1

/-- The label `V` has the parity `p`, as in `Conventions.parity`. -/
def IsPar (D : Notes tr) (V : Label) (p : ZMod 2) : Prop :=
  (∀ i N γ, D.R.ren i N V γ ∈ Exchange.RawPar p) ∧ (p ≠ 0 → ∀ i N f, D.z i N V f = 0)

/-- **Leaf B3', translations on the torus; the leaf is `SeamTranslation D.raw`.** All fields of a word move by the same vector of `a₀ ℤ⁴`, and each field
moves back into the box by its own number of periods. The expectation gets one sign for each odd field and each passage through the seam.
True for every `D` with `Grid`: it is a change of variables in the integral at finite cutoff, with a sign at the sites that passed the seam. The Haar measure,
the plaquettes and the overlap operator do not change, and a site has 12 gluino components, so the Berezin integral does not change either. The
finite set `S` only bounds the numbers of periods.
Source: Operators, Lemma 1 (17), which uses the cyclic symmetry without a proof; Translations (3) for a shift. Owner: upstream, see `WANTED.md`. Closest merged: nothing found. -/
def SeamTranslation (D : Notes tr) : Prop :=
  ∀ᶠ i in atTop, ∀ (𝓥 : Finset Label) (S : Finset (Fin 4 → ℤ)) (par : Label → ZMod 2) (δ : ℝ) (q : Fin 4 → ℤ),
    (∀ V ∈ 𝓥, V ∈ D.G ∧ IsPar D V (par V)) → 0 < δ → ∀ᶠ N in atTop, ∀ w : List (Mark × (Fin 4 → ℤ)),
      (∀ s ∈ w, s.1.1 ∈ 𝓥 ∧ s.2 ∈ S) → Inside tr i δ (w.map Prod.fst) → Inside tr i δ (w.map (wrap D i q)) →
        wordVal D.R D.z i N (w.map (wrap D i q)) =
          (w.map fun s => seamSign (par s.1.1) s.2).prod * wordVal D.R D.z i N (w.map Prod.fst)

theorem wrapVec_zero (D : Notes tr) (i : ℕ) (q : Fin 4 → ℤ) : wrapVec D i q 0 = gridVec D q := by
  unfold wrapVec gridVec; congr 1; funext μ; simp

/-- Without passages through the seam this is `GridTranslation`. -/
theorem gridTranslation_of_seam {D : Notes tr} (hC : Conventions D) (h : SeamTranslation D) : GridTranslation D := by
  classical
  choose! par hp using hC.parity
  filter_upwards [h] with i h 𝓥 δ q h𝓥 hδ
  filter_upwards [h 𝓥 {0} par δ q (fun V hV => ⟨h𝓥 V hV, hp V (h𝓥 V hV)⟩) hδ] with N h w hw h1 h2
  have e1 : (w.map fun p => (p, (0 : Fin 4 → ℤ))).map Prod.fst = w := by simp [Function.comp_def]
  have e2 : (w.map fun p => (p, (0 : Fin 4 → ℤ))).map (wrap D i q) = w.map (shiftM (gridVec D q)) := by
    simp [Function.comp_def, wrap, wrapVec_zero]
  have e3 : ((w.map fun p => (p, (0 : Fin 4 → ℤ))).map fun s => seamSign (par s.1.1) s.2).prod = 1 := by
    simp [Function.comp_def, seamSign]
  have := h (w.map fun p => (p, 0)) (fun s hs => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hs; exact ⟨hw p hp, Finset.mem_singleton_self _⟩) (by rwa [e1]) (by rw [e2]; exact h2)
  rwa [e1, e2, e3, one_mul] at this

/-- `wordVal_step` with a sign (or any factor) for each field. -/
theorem wordVal_signed (R : Renormalization tr) (z : ℕ → ℕ → Label → Test → ℂ) (i N : ℕ) {ι : Type*} (P : ι → Prop) (σ s : ι → Mark) (c : ι → ℂ)
    (H : ∀ w : List ι, (∀ p ∈ w, P p) → wordVal R 0 i N (w.map σ) = (w.map c).prod * wordVal R 0 i N (w.map s))
    (hz : ∀ p, P p → z i N (σ p).1 (σ p).2 = c p * z i N (s p).1 (s p).2) (w : List ι) (hw : ∀ p ∈ w, P p) :
    wordVal R z i N (w.map σ) = (w.map c).prod * wordVal R z i N (w.map s) := by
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
  have key : ∀ l u : List ι, (∀ p ∈ u, P p) → (∀ p ∈ l, P p) →
      expect (tr.β i N) (tr.m i N) (((u.map σ).map S).prod * ((l.map σ).map C).prod) = (u.map c).prod * (l.map c).prod *
        expect (tr.β i N) (tr.m i N) (((u.map s).map S).prod * ((l.map s).map C).prod) := by
    intro l
    induction l with
    | nil => intro u hu _; simpa only [List.map_nil, List.prod_nil, mul_one, ← h0] using H u hu
    | cons p l ih =>
      intro u hu hl
      have hp := hl p List.mem_cons_self
      have hl' : ∀ q ∈ l, P q := fun q hq => hl q (List.mem_cons_of_mem _ hq)
      have a := ih (u ++ [p]) (fun q hq => by
        rcases List.mem_append.1 hq with h | h
        · exact hu q h
        · rw [List.mem_singleton.1 h]; exact hp) hl'
      have b := ih u hu hl'
      simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, mul_one] at a
      rw [List.map_cons (f := σ), List.map_cons (f := s), split, split, b, show e (σ p) = c p * e (s p) from hz p hp]
      simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, mul_one]
      rw [a]; ring
  have := key w [] (by simp) hw
  simpa only [List.map_nil, List.prod_nil, one_mul, ← h1] using this

/-- With the condition on the scalar, only the words without subtraction must be moved. A period is a vector of `a₀ ℤ⁴` by `Grid.cells`. -/
theorem seamTranslation_of_raw {D : Notes tr} (hG : Grid D) (h : SeamTranslation D.raw) (hz : ScalarTranslation D) : SeamTranslation D := by
  obtain ⟨m, -, hm⟩ := hG.cells 0
  filter_upwards [h, hz, hm] with i h hz ⟨H, hH⟩ 𝓥 S par δ q h𝓥 hδ
  let Q : (Fin 4 → ℤ) → Fin 4 → ℤ := fun n μ => q μ + 4 * H * m * n μ
  have hQ : ∀ n, wrapVec D i q n = gridVec D (Q n) := fun n => by
    unfold wrapVec gridVec; congr 1; funext μ; simp only [Q]; rw [hH]; push_cast; ring
  have hz' : ∀ᶠ N in atTop, ∀ n ∈ S, ∀ V ∈ 𝓥, ∀ f : Test, Inside tr i δ [(V, f)] → Inside tr i δ [shiftM (gridVec D (Q n)) (V, f)] →
      D.z i N V (shiftT (gridVec D (Q n)) f) = D.z i N V f :=
    (Filter.eventually_all_finset S).2 fun n _ => (Filter.eventually_all_finset 𝓥).2 fun V hV => hz V (h𝓥 V hV).1 δ (Q n) hδ
  filter_upwards [h 𝓥 S par δ q (fun V hV => ⟨(h𝓥 V hV).1, (h𝓥 V hV).2.1, fun _ _ _ _ => rfl⟩) hδ, hz'] with N h hz w hw h1 h2
  refine wordVal_signed D.R D.z i N (fun s => (s.1.1 ∈ 𝓥 ∧ s.2 ∈ S) ∧ Inside tr i δ [s.1] ∧ Inside tr i δ [wrap D i q s]) (wrap D i q) Prod.fst
    (fun s => seamSign (par s.1.1) s.2) ?_ ?_ w ?_
  · intro v hv
    refine h v (fun s hs => (hv s hs).1) (fun p hp => ?_) fun p hp => ?_
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp; exact (hv r hr).2.1 _ List.mem_cons_self
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp; exact (hv r hr).2.2 _ List.mem_cons_self
  · rintro ⟨⟨V, f⟩, n⟩ ⟨⟨hV, hn⟩, b, c⟩
    simp only [wrap, hQ] at c ⊢
    have e := hz n hn V hV f b c
    by_cases p : par V = 0
    · simpa [seamSign, p, shiftM] using e
    · have z0 := (h𝓥 V hV).2.2 p
      simp [shiftM, z0]
  · intro s hs
    refine ⟨hw s hs, fun r hr => ?_, fun r hr => ?_⟩
    · rw [List.mem_singleton.1 hr]; exact h1 _ (List.mem_map_of_mem hs)
    · rw [List.mem_singleton.1 hr]; exact h2 _ (List.mem_map_of_mem hs)

end LatticeDag.BoundsSplit
