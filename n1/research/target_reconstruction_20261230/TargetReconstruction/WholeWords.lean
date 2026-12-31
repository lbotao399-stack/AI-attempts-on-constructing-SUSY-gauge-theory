import TargetReconstruction.TurnDefect

/-!
# Right angles from whole words (Step 17)

`DefectsVanish` asks for words in which some factors have turned labels, one factor is a defect, and the others are turned fields. Upstream's packet 211 (§§3, 4) compares only *whole* words: all factors are the forward fields of the target, or all
are reference fields. `HasReference` is that comparison, and it is enough for `TurnLaws.rotation` (`rotation_of_reference`). No word with fields of both kinds occurs.

**What is asked.** There are other local fields `R n`, on lattices and with couplings that may be different from those of `F n`, so that
* the values of each word in `R n` and of the same word in `F n` have the difference zero in the limit of the cutoff (packet 211, §3);
* the fields `R n` turn exactly, site by site.

Both are asked for all labels, and both are open: the first is an estimate, and the second needs a construction of `R n`. Packet 211 has the exact symmetry of the reference only after the limit of the cutoff. It says that it holds at the cutoff "if the chosen finite auxiliary
history is equivariant". `rotation_of_whole` therefore asks less of `R n`: `DefectsVanish` for `R n` only.

**What would be empty.** If `R n` is any functional on words whose values agree for `w` and the turned word in the limit, then the hypothesis is the conclusion in other words: take the values of `F n` for `R n`. The same is true for the comparison of the turned labels with the turned fields:
`rotation_iff` says that for a turn in a coordinate plane this is equivalent to the conclusion, word by word. The content of `HasReference` is that the `R n` are local fields with an exact law at each site; the change of variables in the integral does the rest.
-/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- **Exact turns at each site**: all defects for the turns in the coordinate planes are zero. -/
def SiteFields.TurnsExactly {o : Ops V} {N : ℕ+} (R : SiteFields o N) : Prop :=
  ∀ i j, i ≠ j → ∀ A B : SL2, QuarterLift i j A B → ∀ v x U, R.siteDefect i j A B v x U = 0

/-- **Reference fields that turn exactly**, with the same limits for whole words, at the period `d`. -/
def HasReference (o : Ops V) (d : ℝ) (c : SU2 → ℝ) (β : ℕ → ℝ) (N : ℕ → ℕ+) (F : ∀ n, SiteFields o (N n)) : Prop :=
  ∃ (β' : ℕ → ℝ) (N' : ℕ → ℕ+) (R : ∀ n, SiteFields o (N' n)), (∀ n, (R n).TurnsExactly) ∧
    ∀ w, Separate d w → Tendsto (fun n => (R n).value d (β' n) c w - (F n).value d (β n) c w) atTop (𝓝 0)

variable {o : Ops V} {d : ℝ} {c : SU2 → ℝ} {β : ℕ → ℝ} {N : ℕ → ℕ+}

theorem defectsVanish_of_exact (hd : 0 < d) {F : ∀ n, SiteFields o (N n)} (h : ∀ n, (F n).TurnsExactly) : DefectsVanish o d c β N F := by
  intro i j ne A B q u u' t v f f' _ _ hf
  have z n U : (F n).turnDefect d i j A B v f f' U = 0 := by
    rw [defectAtSites V o (N n) (F n) d hd i j ne A B q v f f' hf U]
    exact Finset.sum_eq_zero fun x _ => by rw [h n i j ne A B q, h n i j ne A B q]; simp
  refine tendsto_const_nhds.congr fun n => ?_
  have e : (fun U => (t.map fun e => (F n).smeared d e.1 e.2 U).prod * (F n).turnDefect d i j A B v f f' U *
      quarterGluino i j (u'.map fun e => (F n).smeared d e.1 e.2 (quarterLinks i j U)).prod) = fun _ => 0 := by
    funext U
    rw [z, mul_zero, zero_mul]
  rw [e]
  unfold expectation latticeIntegral
  simp only [mul_zero, map_zero, integral_zero, zero_div]

/-- The comparison of whole words, with a reference whose defects tend to zero. -/
theorem rotation_of_whole (hd : 0 < d) (hc : IsCutoff c) (F : ∀ n, SiteFields o (N n)) {S : Word V → ℂ}
    (hS : ∀ w, Separate d w → Tendsto (fun n => (F n).value d (β n) c w) atTop (𝓝 (S w)))
    {β' : ℕ → ℝ} {N' : ℕ → ℕ+} (R : ∀ n, SiteFields o (N' n)) (hR : DefectsVanish o d c β' N' R)
    (h : ∀ w, Separate d w → Tendsto (fun n => (R n).value d (β' n) c w - (F n).value d (β n) c w) atTop (𝓝 0)) :
    ∀ A B : SL2, RightAngle A B → ∀ w w' : Word V, Separate d w → Turned o A B w w' → S w' = S w :=
  rotationFromDefect V o d c β' N' R S hd hc (fun w hw => by simpa using (h w hw).add (hS w hw)) hR

/-- **The clause `TurnLaws.rotation` from whole words.** -/
theorem rotation_of_reference (hd : 0 < d) (hc : IsCutoff c) (F : ∀ n, SiteFields o (N n)) {S : Word V → ℂ}
    (hS : ∀ w, Separate d w → Tendsto (fun n => (F n).value d (β n) c w) atTop (𝓝 (S w))) (h : HasReference o d c β N F) :
    ∀ A B : SL2, RightAngle A B → ∀ w w' : Word V, Separate d w → Turned o A B w w' → S w' = S w := by
  obtain ⟨β', N', R, e, h⟩ := h
  exact rotation_of_whole hd hc F hS R (defectsVanish_of_exact hd e) h

/-- **Without a reference the comparison is the conclusion.** For a turn in a coordinate plane: `S w' = S w` if and only if the word `w'` (turned labels) and the word of the turned fields have the same limit. -/
theorem rotation_iff (hc : IsCutoff c) (F : ∀ n, SiteFields o (N n)) {w w' : Word V} {s s' : ℂ} {i j : Fin 4} (ne : i ≠ j)
    (hs : Tendsto (fun n => (F n).value d (β n) c w) atTop (𝓝 s)) (hs' : Tendsto (fun n => (F n).value d (β n) c w') atTop (𝓝 s')) :
    s' = s ↔ Tendsto (fun n => (F n).value d (β n) c w' -
      expectation (β n) c fun U => quarterGluino i j (w.map fun e => (F n).smeared d e.1 e.2 (quarterLinks i j U)).prod) atTop (𝓝 0) := by
  have e n : expectation (β n) c (fun U => quarterGluino i j (w.map fun e => (F n).smeared d e.1 e.2 (quarterLinks i j U)).prod) = (F n).value d (β n) c w := by
    have h := turnExpectation (N n) (β n) c hc i j ne fun U => (w.map fun e => (F n).smeared d e.1 e.2 U).prod
    beta_reduce at h
    exact h
  rw [funext fun n => congrArg _ (e n)]
  refine ⟨fun h => ?_, fun h => sub_eq_zero.1 (tendsto_nhds_unique (hs'.sub hs) h)⟩
  simpa [h] using hs'.sub hs

end
end TargetReconstruction
