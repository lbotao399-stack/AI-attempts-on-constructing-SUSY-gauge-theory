import LocalProduct

/-!
# Replace exactly one slot in an arbitrary ordered product

The keys represent positions, not charge types. Distinct keys are
allowed to have equal charge labels.
-/
noncomputable section
open Filter
namespace LocalCharge
variable {I E : Type} [AddCommGroup E] [Module ℂ E]

variable {κ : Type} [DecidableEq κ]

def pick (A G : κ → Family I E) (s : Finset κ) (j : κ) : Family I E :=
  if j ∈ s then A j else G j

def run (A G : κ → Family I E) (s : Finset κ) (w : List κ) (Ω : E) : I → E :=
  fun i => (w.map (pick A G s)).prod i Ω

theorem run_cons (A G : κ → Family I E) (s : Finset κ) (j : κ) (w : List κ)
    (Ω : E) (i : I) : run A G s (j::w) Ω i = pick A G s j i (run A G s w Ω i) := rfl

theorem outside (A G : κ → Family I E) (s : Finset κ) {j : κ} (w : List κ)
    (hj : j ∉ w) : w.map (pick A G (s.erase j)) = w.map (pick A G s) := by
  apply List.map_congr_left
  intro y hy
  have ne : y ≠ j := fun eq => hj (eq ▸ hy)
  simp [pick, ne]

theorem one_slot {P : Gauge E} {f : Filter I} {B r : I → ℝ}
    {Ω : E} {L : Set (Family I E)} {A G : κ → Family I E} {s : Finset κ}
    {j : κ} (hj : j ∈ s) (step : Step P f B r Ω L (A j - G j))
    {w : List κ} (nd : w.Nodup)
    (other : ∀ y ∈ w, y ≠ j → Safe P f B L Ω (pick A G s y)) :
    P.Small f B r (fun i => run A G s w Ω i - run A G (s.erase j) w Ω i) := by
  induction w with
  | nil =>
    simp only [run, List.map_nil, List.prod_nil, sub_self]
    exact Gauge.small_zero
  | cons y w ih =>
    obtain ⟨hn, nt⟩ := List.nodup_cons.mp nd
    by_cases same : y = j
    · subst y
      have loc : ∀ R ∈ w.map (pick A G s), Allowed L Ω R := by
        intro R hR
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hR
        exact (other z (List.mem_cons_of_mem _ hz) (fun eq => hn (eq ▸ hz))).1
      apply (step.suffix _ loc).congr
      apply Eventually.of_forall
      intro i
      simp only [run_cons]
      have tail : run A G (s.erase j) w Ω = run A G s w Ω := by
        unfold run; rw [outside A G s w hn]
      rw [tail, show pick A G s j = A j by simp [pick,hj],
        show pick A G (s.erase j) j = G j by simp [pick]]
      rfl
    · have pre := other y List.mem_cons_self same
      have t := ih nt (fun z hz => other z (List.mem_cons_of_mem _ hz))
      apply (step.pass_prefix pre t).congr
      apply Eventually.of_forall
      intro i
      simp only [run_cons, map_sub, show pick A G (s.erase j) y = pick A G s y by simp [pick,same]]

#print axioms LocalCharge.pick
#print axioms LocalCharge.run
#print axioms LocalCharge.run_cons
#print axioms LocalCharge.outside
#print axioms LocalCharge.one_slot
end LocalCharge
