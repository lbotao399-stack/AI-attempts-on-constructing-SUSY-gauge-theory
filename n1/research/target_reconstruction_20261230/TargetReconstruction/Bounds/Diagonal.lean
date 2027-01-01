import TargetReconstruction.Bounds.DiagonalCount

/-! Extend convergence from the sampled words and take the pointwise limit. -/

namespace TargetReconstruction.Bounds
open Paper Filter CutoffProof Function
open scoped Topology SchwartzMap
noncomputable section

namespace Diagonal

variable {k : ℕ} {R : Type} [AddCommGroup R] [Module ℂ R]
variable {T : ℕ → Word R → ℂ} {K : Fin k → Set Space}

/-- Free one slot at a time, keeping the other unsampled slots fixed. -/
private lemma extend_slots {X : Type} (d : Fin k → ℕ → X) (A : Fin k → X → Prop)
    (hd : ∀ j r, A j (d j r)) (P : (Fin k → X) → Prop)
    (base : ∀ r : Fin k → ℕ, P (fun j => d j (r j)))
    (step : ∀ f, (∀ j, A j (f j)) → ∀ j, (∀ r, P (update f j (d j r))) → P f) :
    ∀ f, (∀ j, A j (f j)) → P f := by
  have aux (s : Finset (Fin k)) : ∀ f, (∀ j, A j (f j)) →
      (∀ j ∉ s, ∃ r, f j = d j r) → P f := by
    induction s using Finset.induction_on with
    | empty =>
      intro f _ h
      choose r hr using fun j => h j (Finset.notMem_empty j)
      rw [show f = fun j => d j (r j) from funext hr]
      exact base r
    | @insert i s _ ih =>
      intro f hf hs
      apply step f hf i
      intro r
      apply ih
      · intro j
        by_cases h : j = i
        · subst j
          rw [update_self]
          exact hd i r
        rw [update_of_ne h]
        exact hf j
      · intro j hj
        by_cases h : j = i
        · subst j
          exact ⟨r, update_self _ _ _⟩
        rw [update_of_ne h]
        exact hs j (by simp only [Finset.mem_insert, h, hj, or_self, not_false_eq_true])
  exact fun f hf => aux Finset.univ f hf fun j hj => (hj (Finset.mem_univ j)).elim

private lemma extend_tests (hk : ∀ j, IsClosed (K j)) (hm : ∀ᶠ n in atTop, Multi (T n) K)
    (hb : PointBound T K) (d : ∀ L : Set Space, ℕ → supported L)
    (hd : ∀ L, DenseRange (d L)) (v : Fin k → R)
    (hc : ∀ r : Fin k → ℕ, Converges fun n =>
      T n (word v (fun j => (d (K j) (r j)).val))) :
    ∀ g, Fits K g → Converges fun n => T n (word v g) := by
  refine extend_slots (fun j r => (d (K j) r).val) (fun j f => tsupport f ⊆ K j)
    (fun j r => (mem_supported (hk j) _).mp (d _ r).property)
    (fun g => Converges fun n => T n (word v g)) hc ?_
  intro g hg j ih
  obtain ⟨F, he, heq⟩ := equicontinuous_slot hm hb v hg j (hk j)
  let x : supported (K j) := ⟨g j, (mem_supported (hk j) _).mpr (hg j)⟩
  have h := converge_dense he (hd (K j)) (fun r =>
    (ih r).congr (heq.mono fun _ hn => (hn (d (K j) r)).symm)) x
  apply h.congr
  filter_upwards [heq] with n hn
  rw [hn x, show x.val = g j from rfl, update_eq_self]

/-- Eventual linearity extends convergence to the span. -/
private lemma converge_span {b : ℕ → R} (hb : Submodule.span ℂ (Set.range b) = ⊤)
    (u : ℕ → R → ℂ)
    (hl : ∀ᶠ n in atTop, ∀ (z : ℂ) x y, u n (z • x + y) = z * u n x + u n y)
    (hc : ∀ r, Converges fun n => u n (b r)) (x : R) : Converges fun n => u n x := by
  have hx : x ∈ Submodule.span ℂ (Set.range b) := by rw [hb]; exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨r, rfl⟩ := hy
    exact hc r
  | zero =>
    refine ⟨0, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [hl] with n hn
    exact (map_zero (linear (u n) hn)).symm
  | add y w _ _ ihy ihw =>
    obtain ⟨a, ha⟩ := ihy
    obtain ⟨c, hc⟩ := ihw
    refine ⟨a + c, (ha.add hc).congr' ?_⟩
    filter_upwards [hl] with n hn
    exact (map_add (linear (u n) hn) y w).symm
  | smul z y _ ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨z * a, (tendsto_const_nhds.mul ha).congr' ?_⟩
    filter_upwards [hl] with n hn
    exact (map_smul (linear (u n) hn) z y).symm

lemma extend_words (hk : ∀ j, IsClosed (K j)) (hm : ∀ᶠ n in atTop, Multi (T n) K)
    (hb : PointBound T K) {b : ℕ → R} (hs : Submodule.span ℂ (Set.range b) = ⊤)
    (d : ∀ L : Set Space, ℕ → supported L) (hd : ∀ L, DenseRange (d L))
    (hc : ∀ a r : Fin k → ℕ, Converges fun n =>
      T n (word (b ∘ a) (fun j => (d (K j) (r j)).val)))
    (v : Fin k → R) (g : Fin k → Test) (hg : Fits K g) :
    Converges fun n => T n (word v g) := by
  refine extend_slots (fun _ => b) (fun _ _ => True) (fun _ _ => trivial)
    (fun w => Converges fun n => T n (word w g))
    (fun a => extend_tests hk hm hb d hd (b ∘ a) (hc a) g hg) ?_ v (fun _ => trivial)
  intro w _ j ih
  have h := converge_span hs (fun n x => T n (word (update w j x) g))
    (hm.mono fun _ hn => hn.label w g hg j) ih (w j)
  rwa [update_eq_self] at h

end Diagonal
open Diagonal

/-- A single subsequence gives continuous multilinear limits on all admissible supports. -/
theorem diagonalNode : DiagonalNode := by
  intro ι _ R _ _ T G hs hc hk hm hb
  obtain ⟨b, hspan⟩ := hs
  choose d hd using dense_tests
  obtain ⟨φ, hφ, hsample⟩ := extract_words T G b d hc hk hb
  let U (i : ι) (n : ℕ) := T i (φ n)
  let S (i : ι) (w : Word R) := limUnder atTop fun n => U i n w
  have hm' (i k K) (hK : G i k K) : ∀ᶠ n in atTop, Multi (U i n) K :=
    hφ.tendsto_atTop.eventually (hm i k K hK)
  have hb' (i k K) (hK : G i k K) : PointBound (U i) K := by
    intro v g hg
    obtain ⟨B, hB⟩ := hb i k K hK v g hg
    exact ⟨B, hφ.tendsto_atTop.eventually hB⟩
  refine ⟨φ, S, hφ, ?_⟩
  intro i k K hK
  obtain ⟨L, hL, hsub, hlim⟩ := hsample i k K hK
  have ht (v : Fin k → R) (g : Fin k → Test) (hg : Fits K g) :
      Tendsto (fun n => U i n (word v g)) atTop (𝓝 (S i (word v g))) :=
    tendsto_nhds_limUnder (extend_words (fun j => (hk i k L hL j).isClosed)
      (hm' i k L hL) (hb' i k L hL) hspan d hd hlim v g
      (fun j => (hg j).trans (hsub j)))
  exact ⟨multi_limit (fun j => (hk i k K hK j).isClosed) (hm' i k K hK) (hb' i k K hK) ht, ht⟩

end
end TargetReconstruction.Bounds
