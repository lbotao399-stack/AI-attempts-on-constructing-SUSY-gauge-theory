import SectorGap.FiniteCover
import Mathlib.Order.Filter.Curry

/-!
# A finite sum of errors on successive period and cutoff tails

Every cofinal rectangle may be further restricted when proving
the test. In applying the test to a converging rectangle no such
restriction is needed.
-/

noncomputable section
namespace SectorGap.Handoff
open Filter Topology

abbrev stage := ℕ × ℕ

def tails : Filter stage := atTop.curry atTop

theorem tails_iff {p : stage → Prop} : (∀ᶠ a in tails, p a) ↔
    ∀ᶠ i in atTop, ∀ᶠ N in atTop, p (i,N) := eventually_curry_iff

instance tails_neBot : NeBot tails := by
  rw [← frequently_true_iff_neBot,tails,frequently_curry_iff]
  exact (Eventually.of_forall fun _ =>
    (Eventually.of_forall fun _ => trivial).frequently).frequently

def along (q e : ℕ → ℕ) (a : stage) : stage := (q a.1,e a.2)

theorem thin {q e : ℕ → ℕ} (hq : StrictMono q) (he : StrictMono e) :
    Tendsto (along q e) tails tails := by
  apply tendsto_iff_forall_eventually_mem.mpr
  intro u hu
  apply tails_iff.mpr
  exact (hq.tendsto_atTop.eventually (mem_curry_iff.mp hu)).mono
    fun i hi => he.tendsto_atTop.eventually hi

variable {J : Type*} [Fintype J]

def Score (u : J → ℂ) : ℝ := ∑ j, ‖u j‖

def Meets (f : stage → J → ℂ) : Prop :=
  ∀ ε > 0, Window.Cover fun i N => Score (f (i,N)) < ε

theorem score_nonneg (u : J → ℂ) : 0 ≤ Score u :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem score_zero (u : J → ℂ) : Score u = 0 ↔ ∀ j, u j = 0 := by
  rw [Score, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => norm_nonneg _)]
  simp

theorem score_limit {g : stage → J → ℂ} {u : J → ℂ}
    (h : ∀ j, Tendsto (fun a => g a j) tails (𝓝 (u j))) :
    Tendsto (fun a => Score (g a)) tails (𝓝 (Score u)) :=
  tendsto_finset_sum _ fun j _ => (h j).norm

theorem Meets.zero {f : stage → J → ℂ} (ok : Meets f)
    {q e : ℕ → ℕ} (hq : StrictMono q) (he : StrictMono e)
    {u : J → ℂ} (lim : ∀ j, Tendsto (fun a : stage => f (q a.1,e a.2) j) tails (𝓝 (u j))) :
    ∀ j, u j = 0 := by
  apply (score_zero u).mp
  apply le_antisymm _ (score_nonneg _)
  by_contra! h
  have small := (ok (Score u / 2) (half_pos h)).recurrent q e hq he
  have big := tails_iff.mp ((score_limit (g := fun a : stage => f (q a.1,e a.2)) lim).eventually_const_lt (half_lt_self h))
  obtain ⟨i, hi, bi⟩ := (small.and_eventually big).exists
  obtain ⟨N, hn, bn⟩ := (hi.and_eventually bi).exists
  exact lt_asymm hn bn

theorem meets_of_refine {f : stage → J → ℂ}
    (lim : ∀ q e : ℕ → ℕ, StrictMono q → StrictMono e →
      ∃ p c : ℕ → ℕ, StrictMono p ∧ StrictMono c ∧
      ∀ j, Tendsto (fun a : stage => f (q (p a.1),e (c a.2)) j) tails (𝓝 0)) : Meets f := by
  intro ε hε
  apply Window.Recurrent.cover
  intro q e hq he
  obtain ⟨p,c,hp,hc,h⟩ := lim q e hq he
  let g : stage → J → ℂ := fun a => f (q (p a.1),e (c a.2))
  have t := score_limit (g := g) (u := fun _ => 0) h
  rw [(score_zero _).mpr (fun _ => rfl)] at t
  have small := tails_iff.mp (t.eventually_lt_const hε)
  by_contra b
  have bad := hp.tendsto_atTop.eventually (not_frequently.mp b)
  obtain ⟨i,hi,bi⟩ := (small.and bad).exists
  obtain ⟨N,hn,bn⟩ := (hi.and (hc.tendsto_atTop.eventually (not_frequently.mp bi))).exists
  exact bn hn

#print axioms SectorGap.Handoff.tails_iff
#print axioms SectorGap.Handoff.tails_neBot
#print axioms SectorGap.Handoff.thin
#print axioms SectorGap.Handoff.score_nonneg
#print axioms SectorGap.Handoff.score_zero
#print axioms SectorGap.Handoff.score_limit
#print axioms SectorGap.Handoff.Meets.zero
#print axioms SectorGap.Handoff.meets_of_refine
end SectorGap.Handoff
