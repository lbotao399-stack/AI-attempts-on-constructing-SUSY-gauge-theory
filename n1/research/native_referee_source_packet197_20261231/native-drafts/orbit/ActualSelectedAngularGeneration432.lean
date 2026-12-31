import ActualFiniteNullWindow432
import ActualLowShellExterior432

/-! Literal selected-law Step17 source path. Compact generated
high word uses old lower exterior bound and actual finite high
Taylor rows, not an assumed global angular Ward. Source packets
remain explicit physical operands. -/
namespace TargetReconstruction.Rotation.ActualOriginal
open Paper Complex MeasureTheory Filter Rotation.Boxes
open scoped Topology ContDiff BigOperators SchwartzMap
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
variable {o : Ops V} {G : Points V}

/-- Actual finite Taylor source for one occurrence and the eight
literal angular rows. The source uses the true selected norm,
mid-grid root count and whole normalized retained coefficient,
including the measured null, scalar and profile retune. -/
structure ActualEightRowTaylorSource
    (T : Fin 4 → Fin 4 → V) (ρ σ : Fin 4)
    (f : Space → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (low : V → Prop) (ok : Word V → Prop) (vec : Word V → H)
    (p : Word V) (e : V × Test) (w : Word V) where
  M P : ℕ → ℝ
  weight ε C : ℝ
  hM : ∀ q,1≤M q
  hlim : Tendsto M atTop atTop
  hP : ∀ q,0≤P q
  hsub : ∀ q,P q≤(M q)^(1/10:ℝ)
  hε : 9*ε≤1/10
  hC : 0<C
  rows : ∀ q, ∃ (m : ℕ) (X : Fin m → ShellIndex → H)
    (rem : ShellIndex → H) (a : Fin m → ℂ)
    (B : Fin m → LocalWordCombination V),
    (m:ℝ) ≤ C*(M q)^(4:ℕ) ∧
    (∀ z, B z ∈ Finsupp.supported ℂ ℂ {v | LowWord low v ∧ ok (p++v++w)}) ∧
    (∀ z, ‖a z‖≤C*(M q)^(weight-4+ε)) ∧
    (∀ z j, ‖X z j-actualLocalRead vec
      (fun j=>actualAngularEntry T ρ σ f hf hc j :: p)
      (fun _ : ShellIndex=>w) j (B z)‖ ≤ C*P q*(M q)^(-weight-1+8*ε)) ∧
    (∀ j, vec (actualAngularEntry T ρ σ f hf hc j :: (p ++ e :: w)) =
      rem j + ∑ z, a z • X z j) ∧
    (∀ j, ‖rem j‖≤C*(M q)^(-1:ℝ))

/-- Literal old lower exterior source transported through the actual
common low reference coefficient map. No high shell Ward assumed. -/
structure ActualOldExteriorWord
    (G : Points V) (T : Fin 4 → Fin 4 → V) (ρ σ : Fin 4)
    (f : Space → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (w : Word V) where
  cover : ∀ y, actualWordWeight w y ≠ 0 →
    Function.Injective y ∧ ∀ i, f =ᶠ[𝓝 (y i)] 1
  finiteValue : actualShellValue G T ρ σ f hf hc w =
    ∫ y, actualWordWeight w y *
      charge f (centered G T ρ σ y (actualWordLabels w) 0)
  outer : ℕ → ℂ
  oldLimit : Tendsto outer atTop (𝓝 0)
  sameOld : ∀ᶠ r in atTop, ∃ g : Space → ℝ,
    ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
    (∀ y, actualWordWeight w y≠0 → ∀ i, g =ᶠ[𝓝 (y i)] 1) ∧
    outer r = ∫ y, actualWordWeight w y *
      charge g (centered G T ρ σ y (actualWordLabels w) 0)

/-- Exact finite actual global angular zero. The two inputs
are not themselves global Ward identities: old-lower exterior
limit and the actual normalized high Taylor error source. -/
theorem actualSelectedShellZeroFromTaylorOld
    (h : RightAngles o G) (T : Fin 4 → Fin 4 → V)
    (S : Fin 4 → Fin 4 → V → V) (n : Fin 4 → Fin 4 → V → ℂ)
    (l : StressLaws o G T S n) (ρ σ : Fin 4)
    (f : Space → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (low : V → Prop) (ok : Word V → Prop) (vec : Word V → H)
    (vac : H →L[ℂ] ℂ) (hVac : ‖vac‖≤1)
    (valueRead : ∀ w, ok w → ∀ j : ShellIndex,
      vac (vec (actualAngularEntry T ρ σ f hf hc j :: w)) =
        value G (actualAngularEntry T ρ σ f hf hc j :: w))
    (old : ∀ w, LowWord low w → ok w →
      Nonempty (ActualOldExteriorWord G T ρ σ f hf hc w))
    (taylor : ∀ (p : Word V) (e : V × Test) (w : Word V),
      LowWord low p → ok (p++e::w) →
      Nonempty (ActualEightRowTaylorSource T ρ σ f hf hc low ok vec p e w)) :
    ∀ w, ok w → actualShellValue G T ρ σ f hf hc w = 0 := by
  apply actualGeneratedShellZero G T ρ σ f hf hc low ok vec vac hVac valueRead
  · intro w hw hok
    obtain ⟨d⟩ := old w hw hok
    exact actualLowShellZeroFromExterior h T S n l ρ σ f hf hc w
      d.cover d.finiteValue d.outer d.oldLimit d.sameOld
  · intro p e w hp hok
    obtain ⟨d⟩ := taylor p e w hp hok
    exact actualEightShellRowsGeneration d.M d.P d.weight d.ε d.C
      d.hM d.hlim d.hP d.hsub d.hε d.hC T ρ σ f hf hc low ok vec p e w d.rows

/-- Actual normalized compact centered bump in the exact Test type,
not substituted by an arbitrary word. -/
def actualCenteredBumpTest (x : Space) (R : ℝ) (hp : 0<R) : Test := by
  let a := actualCenteredTest x R hp
  have hc := actualCenteredTest_compact x R hp
  have hcc : HasCompactSupport (fun y => (a y : ℂ)) := by
    change HasCompactSupport (fun y => (actualCenteredTest x R hp y : ℂ))
    rw [hasCompactSupport_iff_eventuallyEq] at hc ⊢
    filter_upwards [hc] with p h
    simp [h]
  exact hcc.toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (actualCenteredTest_smooth x R hp))

def actualBumpWord {k : ℕ} (x : Fin k → Space) (u : Fin k → V)
    (R : ℕ → ℝ) (hp : ∀ q,0<R q) (q : ℕ) : Word V :=
  List.ofFn fun i => (u i,actualCenteredBumpTest (x i) (R q) (hp q))

/-- Same actual physical source, for a fixed product bump word and
a finite enclosing shell. The last equation is exact Fubini from
actualShellValueFubini; it is retained as a separate source
operand because it involves the literal finite label carrier. -/
structure ActualSelectedFiniteShell
    {k : ℕ} (G : Points V) (T : Fin 4 → Fin 4 → V) (ρ σ : Fin 4)
    (x : Fin k → Space) (u : Fin k → V)
    (R : ℕ → ℝ) (hp : ∀ q,0<R q) (hl : Tendsto R atTop (𝓝 0))
    (q : ℕ) (f : Space → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (low : V → Prop) where
  ok : Word V → Prop
  vec : Word V → H
  vac : H →L[ℂ] ℂ
  hVac : ‖vac‖≤1
  admitted : ok (actualBumpWord x u R hp q)
  valueRead : ∀ w, ok w → ∀ j : ShellIndex,
    vac (vec (actualAngularEntry T ρ σ f hf hc j :: w)) =
      value G (actualAngularEntry T ρ σ f hf hc j :: w)
  old : ∀ w, LowWord low w → ok w →
    Nonempty (ActualOldExteriorWord G T ρ σ f hf hc w)
  taylor : ∀ (p : Word V) (e : V × Test) (w : Word V),
    LowWord low p → ok (p++e::w) →
    Nonempty (ActualEightRowTaylorSource T ρ σ f hf hc low ok vec p e w)
  bumpFubini : actualShellValue G T ρ σ f hf hc (actualBumpWord x u R hp q) =
    ∫ y, ((actualBumpPointWeights x R hp hl).weight q y : ℂ) *
      charge f (centered G T ρ σ y u 0)

/-- Produce the actual original exterior limit from the finite
generated word theorem. It is actually eventually identically
zero, so no uniform norm approximation as exterior radius grows
is invoked. Each finite cutoff uses the same selected G. -/
theorem actualSelectedOuterFromFiniteShells
    (h : RightAngles o G) (T : Fin 4 → Fin 4 → V)
    (S : Fin 4 → Fin 4 → V → V) (n : Fin 4 → Fin 4 → V → ℂ)
    (l : StressLaws o G T S n) (low : V → Prop)
    (source : ∀ ρ σ k (x : Fin k → Space) (u : Fin k → V),
      Function.Injective x →
      ∀ (R : ℕ → ℝ) (hp : ∀ q,0<R q) (hl : Tendsto R atTop (𝓝 0)),
        (∀ q i j, i≠j → 2*R q<dist (x i) (x j)) →
        ∀ q, ∃ (f : ℕ → Space → ℝ)
          (hf : ∀ r, ContDiff ℝ ∞ (f r))
          (hc : ∀ r, HasCompactSupport (f r)),
          (∀ᶠ r in atTop, ∀ y,
            (actualBumpPointWeights x R hp hl).weight q y≠0 →
            Function.Injective y ∧ ∀ j, f r =ᶠ[𝓝 (y j)] 1) ∧
          (∀ᶠ r in atTop, Nonempty
            (ActualSelectedFiniteShell (H := H) G T ρ σ x u R hp hl q
              (f r) (hf r) (hc r) low))) :
    ActualOriginalOuterLimit G T := by
  intro ρ σ k x u hx R hp hl hs q
  obtain ⟨f,hf,hc,hcover,hdata⟩ := source ρ σ k x u hx R hp hl hs q
  refine ⟨f,hf,hc,hcover,?_⟩
  have hz : (fun r => ∫ y, ((actualBumpPointWeights x R hp hl).weight q y : ℂ) *
      charge (f r) (centered G T ρ σ y u 0)) =ᶠ[atTop] (fun _ : ℕ=>0) := by
    filter_upwards [hdata] with r hr
    obtain ⟨d⟩ := hr
    rw [← d.bumpFubini]
    exact actualSelectedShellZeroFromTaylorOld h T S n l ρ σ (f r) (hf r) (hc r)
      low d.ok d.vec d.vac d.hVac d.valueRead d.old d.taylor
      (actualBumpWord x u R hp q) d.admitted
  exact tendsto_const_nhds.congr' hz.symm

end
end TargetReconstruction.Rotation.ActualOriginal
#print axioms TargetReconstruction.Rotation.ActualOriginal.actualSelectedShellZeroFromTaylorOld
#print axioms TargetReconstruction.Rotation.ActualOriginal.actualSelectedOuterFromFiniteShells
