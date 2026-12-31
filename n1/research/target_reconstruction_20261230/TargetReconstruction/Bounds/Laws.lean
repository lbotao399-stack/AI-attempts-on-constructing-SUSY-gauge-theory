import TargetReconstruction.Bounds.Nodes
import TargetReconstruction.TargetCutoffs
import TargetReconstruction.Cone.WordsBase

/-! # Periodic laws for the correlations evaluated on the covering labels -/

namespace TargetReconstruction.Bounds
open Matrix Complex Filter Paper
open scoped Topology SchwartzMap ComplexConjugate
noncomputable section

variable {V R : Type}

private def evalWord (ev : V → R) (w : Word V) : Word R :=
  w.map fun e => (ev e.1, e.2)

private theorem apart_eval (ev : V → R) {d ε : ℝ} {w : Word V} (hw : Apart d ε w) :
    Apart d ε (evalWord ev w) := by
  simpa only [Apart, evalWord, List.forall_mem_map, List.pairwise_map] using hw

private theorem separate_eval (ev : V → R) {d : ℝ} {w : Word V} (hw : Separate d w) :
    Separate d (evalWord ev w) := by
  obtain ⟨ε, hε, ha⟩ := hw
  exact ⟨ε, hε, apart_eval ev ha⟩

variable [AddCommGroup V] [Module ℂ V] {o : Ops V}
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
variable {X : RawArray p N Z} {ev : V →ₗ[ℂ] X.R} {S : ℕ → Word X.R → ℂ}

private theorem eval_par (h : Covers X o ev) (v : V) :
    ev (o.par v) = X.turn (-1,-1) • ev v :=
  h.rot _ _ Cone.Words.right v

/-- The field of a covering label is the raw field of its evaluation. -/
private def sites (h : Covers X o ev) (m n : ℕ) : SiteFields o (N m n) where
  φ := (X.Φ m n).comp ev
  tame v := X.tame m n (ev v)
  parity v x U := by
    rw [LinearMap.comp_apply, eval_par h]
    exact X.parity m n (ev v) x U
  step μ v x U := by
    simp only [LinearMap.comp_apply, X.step, apply_ite ev, eval_par h]

private theorem first_eval (h : Covers X o ev) {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ} {φ : ℕ → ℕ}
    (hc : IsCutoff c) (hp : ∀ m, 0 < p m) (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (hφ : StrictMono φ) (hS : X.CutoffLimit c β φ S) (m : ℕ) :
    FirstLaws o (p m) (fun w => S m (evalWord ev w)) := by
  refine firstLaws_of_target targetCutoffs firstFromCutoff o (β := fun n => β m (φ n))
    (N := fun n => N m (φ n)) (fun n => sites h m (φ n)) (hp m) hc
    ((hN m).comp hφ.tendsto_atTop) ?_
  intro w hw
  refine (hS m _ (separate_eval ev hw)).congr' (Eventually.of_forall fun n => ?_)
  simp only [RawArray.value, evalWord, List.map_map, Function.comp_def, SiteFields.value,
    SiteFields.smeared, sites, LinearMap.comp_apply, eval_par h]

private theorem null_zero {d : ℝ} {T : Word V → ℂ} (f : FirstLaws o d T) : NullAt d T 0 := by
  intro u u' g hw
  have he := f.linear_label u u' 1 0 0 g hw
  rw [one_smul, add_zero, one_mul] at he
  exact add_left_cancel (he.symm.trans (add_zero _).symm)

private theorem turns_eval (h : Covers X o ev) (laws : X.Laws S) (m : ℕ)
    (f : FirstLaws o (p m) (fun w => S m (evalWord ev w))) :
    TurnLaws o (p m) (fun w => S m (evalWord ev w)) where
  rotation A B hAB w w' hw ht := by
    apply laws.rotation m A B hAB _ _ (separate_eval ev hw)
    rw [evalWord, evalWord, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    unfold Turned at ht
    exact ht.imp fun e _ he => ⟨(congrArg ev he.1).trans (h.rot A B hAB e.1), he.2⟩
  star_star v := by
    rw [h.star_star, sub_self]
    exact null_zero f
  star_rot A B A' B' _ hB hA v := by
    rw [h.star_rot A B A' B' hB hA, sub_self]
    exact null_zero f

private theorem remaining_eval (h : Covers X o ev) (laws : X.Laws S) (hp : Tendsto p atTop atTop)
    (hcells : ∃ ℓ > 0, ∀ᶠ m in atTop, ∃ H : ℕ, p m = 2 * H * ℓ) :
    Remaining o p (fun m w => S m (evalWord ev w)) := by
  classical
  refine ⟨hp, hcells, ?_, ?_⟩
  · intro m k a w w' hw hr
    simp only [evalWord, List.map_append]
    apply laws.reflection m k a (fun i => evalWord ev (w i)) (fun i => evalWord ev (w' i))
    · intro i
      refine ⟨separate_eval ev (hw i).1, ?_⟩
      rw [evalWord, List.forall_mem_map]
      exact (hw i).2
    · intro i
      rw [evalWord, evalWord, ← List.map_reverse, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      have hi := hr i
      unfold Reflected at hi
      exact hi.imp fun e _ he => ⟨(congrArg ev he.1).trans (h.star e.1), he.2⟩
  · intro A
    obtain ⟨C, K, j, hmany⟩ := laws.many (A.image ev)
    refine ⟨C, K, j, hmany.mono ?_⟩
    intro m hm ε w hε hε' hA ha hbox
    have hmem : ∀ e ∈ evalWord ev w, e.1 ∈ A.image ev := by
      rw [evalWord, List.forall_mem_map]
      exact fun e he => Finset.mem_image_of_mem ev (hA e he)
    have bound := hm ε _ hε hε' hmem (apart_eval ev ha) (by
      rw [evalWord, List.forall_mem_map]
      exact hbox)
    simpa only [evalWord, List.map_map, Function.comp_def] using bound

/-- The limits of the cutoffs satisfy the periodic laws on the covering labels. -/
theorem lawsNode : LawsNode := by
  intro c p N β Z X φ S hc hp hN hperiods hcells hφ hS laws V _ _ o ev h
  have first := first_eval h hc hp hN hφ hS
  exact periodicLaws_of_parts first (fun m => turns_eval h laws m (first m))
    (remaining_eval h laws hperiods hcells)

end
end TargetReconstruction.Bounds
