# Exact native receiver and upstream source boundary: prepoint Momentum
#2323 and #2330 have identical TargetReconstruction/PointsFromWords.lean blob032434a038221bb8b622505bf2c4deead02d45db. It imports Words.Compose, Words.Law, Words.Shell, Words.Decay, Words.Rebuild, Words.Local, Words.Assemble and Periodic.EnergySplit; proves pointsFromWords := compose lawNode shellNode decayNode rebuildNode localNode assembleNode Periodic.splitNode. Words/Compose.lean blob9bf78042e3506dc890b533ad9638c0418be47e05 consumes L.limit and L.momentum, then builds local smooth kernels. Words/Shell.lean blob37c5b8af6a2fea4897e21241199bdd5b55889714 supplies a derivative by one new stress shell, but assumes Momentum. Words/Law.lean blob1f68cb76a13b3933ca754b9952130408e56fa855 proves exact translation/linearity of W from PeriodicLaws + all-disjoined word limits. It does not prove stress flux or high generation. Root/AlgebraMomentum.lean is POST-Wightman operator commutator using Wightman and cannot supply prepoint Momentum. Statements/PointsFromWords.lean blob1175441cae126cdefded0ba4e96c786a44e0a7d5 defines Momentum exactly. These imports are not hidden actual sources of the physical Ward identity.

## Actual finite source inputs (not generic Momentum restatement)
Use the selected physical quotient Q and raw all-label W of prior note, fixed physical stress Θ^Mom and same raw labels under σ vs b outer equality. Existing mathematical supplier: actual older through 4/4.5 map r with products (10) and conservation/translation (14), high Generation Theorem2(a) simultaneous RP approximants. The native source must represent exact lower filtered label set inside Q, fixed actual r, profile derivative coordinates and true lower stress label, explicit actual finite approximant roster from Generation with disjoint support. No new hypothesis that arbitrary high Ward already holds. Three exact steps:
- For lower words and actual compact cutoff, stress shell identity with profile derivative (14). For a finite lower word E in small U, sum individual translated factors and transfer derivative to the LOWER spectator word W by plain translation derivative on fixed finite tests. This derivative source is prepoint profile norm continuity (actual Volume and finite derivative orders). Thus exact shell( E,W )= movedDerivative(E,W) with target Θ^Mom plus sign causing shell=−derivative acting on W. This holds entrywise on actual lower basis combinators and finite expansions.
- For high V and lower W, use actual Generation finite approximants E_n in U simultaneously for all finite insertions: Θ^Mom_{μσ}(∂_μ χ)W (μ=0…3) and each derivative profile spectator W^{(j)}. Their exact oriented physical scalar evaluations converge in complex norm to evaluations of single (V,g). The moved derivative (not derivative of E_n) is the second series. This is the critical native analytical producer absent from #2323/#2330. It is finitely many simultaneous moment limits on the same physical W and actual fixed coefficient family, not arbitrary functionals or high Ward identity. Transfer derivative back using translation identity of the target W.
- For arbitrary high spectators W, replace each fixed high field by lower combinations in its own strict support neighborhood simultaneously for the two complete words (shell insertion and derivative of central test). Each finite expansion has finitely many coefficient magnitudes, so choose each next tolerance divided by 1+sum absolute current coefficients. Induct on remaining original high slots (the lower approximants have no high slot). For any ε>0 this yields one finite combination of entirely lower spectator words with error <ε in both scalar forms; choose ε=1/(n+1). Apply the high V/lower spectator identity already obtained to each term, then same complex limit uniqueness. This is exact ordered product proof; no arbitrary equality at finite periodic section, no point field. Homogeneous parities split, reorder V to head with same sign both sides, Θ even. All actual derivative tests supported in original profile support. This exact construction provides native family for final receiver.

## Small source-only Lean boundary (not a proof of dynamical producers)
Given above actual selected source registration, the final limit operation is small. It can be implemented without importing point constructions or operator theory; use TargetReconstruction.Words.Nodes (for der) and original finite list combinators. Here is proposed source module; Lean not replayed because current workspace read-only and parent reserves heavy compiler. The two limits are exactly the physical simultaneously generated scalar evaluation sequences, not a postulated Momentum.

```lean
import TargetReconstruction.Words.Nodes
namespace Step17Source.Prepoint
open Filter Paper TargetReconstruction
open scoped Topology
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]

abbrev LowerSum (V : Type) := List (ℂ × Word V)

def evalSum (E : LowerSum V) (F : Word V → ℂ) : ℂ :=
  (E.map fun e => e.1 * F e.2).sum

def shellRead (W : Word V → ℂ) (Θ : Fin 4 → Fin 4 → V)
    (σ : Fin 4) (χ : Test) (l r : Word V) : ℂ :=
  ∑ μ, W ((Θ μ σ, Words.der μ χ) :: (l ++ r))

def derivativeWords (σ : Fin 4) : Word V → List (Word V)
  | [] => []
  | (v,f) :: w => ((v,Words.der σ f) :: w) ::
      ((derivativeWords σ w).map fun t => (v,f) :: t)

def movedRead (W : Word V → ℂ) (σ : Fin 4) (l r : Word V) : ℂ :=
  -((derivativeWords σ r).map fun v => W (l ++ v)).sum

/-- Exact final passage for the actual finite lower-word series.
hEq is the lower translated stress identity on each actual donor word;
hF/hG are the two simultaneous Generation scalar limits in the same W. -/
theorem actualLowerSeriesEqualLimit
    (E : ℕ → LowerSum V) (F G : Word V → ℂ) (x y : ℂ)
    (hEq : ∀ n e, e ∈ E n → F e.2 = G e.2)
    (hF : Tendsto (fun n => evalSum (E n) F) atTop (𝓝 x))
    (hG : Tendsto (fun n => evalSum (E n) G) atTop (𝓝 y)) : x = y := by
  have he : ∀ n, evalSum (E n) F = evalSum (E n) G := by
    intro n
    unfold evalSum
    congr 1
    apply List.map_congr_left
    intro e he
    rw [hEq n e he]
  exact tendsto_nhds_unique (hF.congr fun n => he n) hG

/-- Specialization to actual target-sign stress and one high slot,
with every right spectator low. It does NOT infer the generation limits.
The same E_n is required for the two physical scalar evaluations. -/
theorem actualHighSlotMovedWard
    (W : Word V → ℂ) (Θ : Fin 4 → Fin 4 → V)
    (σ : Fin 4) (χ : Test) (v : V) (f : Test) (r : Word V)
    (E : ℕ → LowerSum V)
    (hLow : ∀ n e, e ∈ E n →
      shellRead W Θ σ χ e.2 r = movedRead W σ e.2 r)
    (hShell : Tendsto (fun n => evalSum (E n)
      (fun l => shellRead W Θ σ χ l r)) atTop
      (𝓝 (shellRead W Θ σ χ [(v,f)] r)))
    (hMoved : Tendsto (fun n => evalSum (E n)
      (fun l => movedRead W σ l r)) atTop
      (𝓝 (movedRead W σ [(v,f)] r))) :
    shellRead W Θ σ χ [(v,f)] r =
      movedRead W σ [(v,f)] r :=
  actualLowerSeriesEqualLimit E _ _ _ _ hLow hShell hMoved

-- The same actualLowerSeriesEqualLimit with F/G the shell and marked
-- profile Read of the CENTRAL slot, and E_n the spectator series,
-- is the second step. hLow now uses the theorem above + exact
-- translation derivative on the same W. Do not use a second selectand.
end
end Step17Source.Prepoint
```

Potential Lean syntax/check: orient tendsto.congr equality explicitly or use tendsto_nhds_unique_of_eventuallyEq from Words/Law.lean if congr binder direction differs; no compile claim. This source is deliberately just the last finite ordered linear-combination passage; it is not a new generic answer to Momentum. The native producer still absent is actual high Generation norm approximation with actual physical Q labels and support and the literal low stress field/corresponding prepoint translation derivative. Original #2330 WordLaws and PeriodicLaws are consumer types, not registration of physical r, Θ, E_n or chronology. Once those exact producers compile, final construction uses the above on target ordered products, the canonical parity move, and the explicit signed target coordinate conversion; then WordLaws := ⟨existing same-W limit, actual Momentum⟩. No score before native source.

Use exact existing native lemma `tendsto_nhds_unique_of_eventuallyEq hF hG (.of_forall he)` for the last line instead of possible `.congr` orientation ambiguity, verified named API in Words/Law.lean. Source-only. Both U10 and B1 independently ACCEPT prior mathematical Momentum §§2–4, including minus sign in movedRead for TARGET stress shell plus derivative; no derivatives of E_n required.
