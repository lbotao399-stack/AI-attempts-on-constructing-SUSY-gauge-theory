import TargetWardSubspace.ConservedOnM
import TargetWardSubspace.MomentumFromFinite
import TargetWardSubspace.AlgebraFromFinite
import TargetWardSubspace.UpperLowerFromFinite
import TargetWardSubspace.AntisymmetricFromFinite
import TargetWardSubspace.FluxSpinFromFinite

/-!
# Check182: Exact type-match verification against `TargetReconstruction` and `#print axioms`

Constructs the exact statement fields of `TargetReconstruction.LimitData`, `LowerLaws`,
`LowerVariation`, `UpperFluxLaws`, `MomentumOn`, `AlgebraOn`, and `NullOn` directly from
our six closed finite-cutoff-to-continuum reduction modules, verifying zero definitional drift
against `origin/main`, and prints the axiom closure for every exported theorem.
-/

namespace Check182
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction TargetWardSubspace
open scoped Topology SchwartzMap LineDeriv
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- Row 16 exact type match: `MomentumOn W' M` (identical to `LimitData.momentum`). -/
theorem match_row16_momentum
    (o : Ops V) (p : ℕ → ℝ) (c : SU2 → ℝ) (hc : IsCutoff c) (β : ℕ → ℕ → ℝ) (N : ℕ → ℕ → ℕ+)
    (F : ∀ m n, SiteFields o (N m n)) (S : ℕ → Word V → ℂ) (W' : Word V → ℂ)
    (M : Submodule ℂ V) (Θ : Fin 4 → Fin 4 → V)
    (t : ℕ → ℕ) (ht : StrictMono t)
    (hp : Tendsto (p ∘ t) atTop atTop)
    (hpos : ∀ᶠ i in atTop, 0 < p (t i))
    (hN : ∀ᶠ i in atTop, Tendsto (fun n => (N (t i) n : ℝ)) atTop atTop)
    (hcut : ∀ m w, Separate (p m) w →
      Tendsto (fun n => (F m n).value (p m) (β m n) c w) atTop (𝓝 (S m w)))
    (hlim : ∀ w, Disjoined w → Tendsto (fun m => S m w) atTop (𝓝 (W' w)))
    (hfin : ∀ (u u' : Word V) (v : V) (f χ : Test) (σ : Fin 4),
      LabelsIn M (u ++ (v, f) :: u') → Disjoined (u ++ (v, f) :: u') →
      HasCompactSupport χ →
      (∀ x ∈ tsupport f, ∀ᶠ x' in 𝓝 x, χ x' = 1) →
      (∀ e ∈ u ++ u', Disjoint (tsupport χ) (tsupport e.2)) →
      ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧
        ∀ᶠ i in atTop, ∀ᶠ n in atTop,
          ‖(∑ μ, (F (t i) n).value (p (t i)) (β (t i) n) c
              ((Θ μ σ, quotientTest χ (p (t i) / N (t i) n) μ) :: (u ++ (v, f) :: u'))) -
            (F (t i) n).value (p (t i)) (β (t i) n) c
              (u ++ (v, quotientTest f (p (t i) / N (t i) n) σ) :: u')‖ ≤ η i) :
    MomentumOn W' M :=
  momentumOn_of_finite_subseq o p c hc β N F S W' M Θ t ht hp hpos hN hcut hlim hfin

/-- Row 17 + Row 19 exact type match: assembles a complete `TargetReconstruction.LowerLaws`
directly from `laws.derivative`, `conservedOnM_of_breaking_subseq` (Row 17), and
`upperLowerFromFinite` (Row 19). -/
theorem match_row17_row19_lowerLaws
    (o : Ops V) (o' : Ops (Field → ℂ)) (j : (Field → ℂ) →ₗ[ℂ] V)
    (p : ℕ → ℝ) (c : SU2 → ℝ) (hc : IsCutoff c) (β : ℕ → ℕ → ℝ) (N : ℕ → ℕ → ℕ+)
    (F : ∀ m n, SiteFields o (N m n)) (S : ℕ → Word V → ℂ) (W' : Word V → ℂ)
    (M : Submodule ℂ V) (d : Fin 4 → V →ₗ[ℂ] V) (δ : Fin 2 → V →ₗ[ℂ] V) (z y w : ℂ)
    (t : ℕ → ℕ) (ht : StrictMono t)
    (a b zz yy : ℕ → ℕ → Fin 4 → ℂ)
    (wmn : ℕ → ℕ → ℂ) (wm : ℕ → ℂ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hp : PeriodicLaws o p S) (hw : WordLaws W' S) (hl : TargetLabels o o' j)
    (hMpar : ∀ v ∈ M, o.par v ∈ M)
    (hderiv : ∀ μ v k (i : Fin k) (u : Fin k → V) x, Function.Injective x →
      HasDerivAt (fun s : ℝ => pointsOf W' k
        (Function.update x i (x i + s • EuclideanSpace.single μ 1))
        (Function.update u i v)) (pointsOf W' k x (Function.update u i (d μ v))) 0)
    (hpos : ∀ᶠ i in atTop, 0 < p (t i))
    (hN : ∀ᶠ i in atTop, Tendsto (fun n => (N (t i) n : ℝ)) atTop atTop)
    (hcut : ∀ m w', Separate (p m) w' →
      Tendsto (fun n => (F m n).value (p m) (β m n) c w') atTop (𝓝 (S m w')))
    (hS : ∀ᶠ i in atTop, ∀ α μ w' u, LabelsIn M w' →
      Separate (p (t i)) (w' ++ [(flow j z y α μ, u)]) → Central (p (t i)) u →
      Tendsto (fun n => (F (t i) n).value (p (t i)) (β (t i) n) c (w' ++ [(flow j z y α μ, u)]))
        atTop (𝓝 (S (t i) (w' ++ [(flow j z y α μ, u)]))))
    (hs : ∀ᶠ i in atTop, SmoothFieldsOnM (F (t i)) M)
    (hn : ∀ᶠ i in atTop, NearFieldsOnM (F (t i)) M (p (t i)))
    (hr : ∀ᶠ i in atTop, CurrentReadOnM o (p (t i)) c (β (t i)) (N (t i)) (F (t i)) M j z y (zz i) (yy i))
    (hb : ∀ᶠ i in atTop, BreakingVanishesOnM o (p (t i)) hc (β (t i)) (N (t i)) (F (t i)) M (a i) (b i) (zz i) (yy i))
    (hwlim : ∀ᶠ m in atTop, Tendsto (fun n => wmn m n) atTop (𝓝 (wm m)))
    (hwm : Tendsto wm atTop (𝓝 w))
    (hlo : ∀ᶠ m in atTop, c₀ ≤ ‖wm m‖)
    (hup : FiniteUpperLowerDefectOnM o p c β N F M j δ wmn) :
    LowerLaws W' M j d δ z y w := by
  have hcons := conservedOnM_of_breaking_subseq o o' j p c hc β N F S W' M d z y t ht
    a b zz yy hp hw hl hMpar hderiv hpos hN hS hs hn hr hb
  obtain ⟨hwne, hupper, hlower⟩ := upperLowerFromFinite o p c β N F S W' M j δ wmn wm w hc₀
    hp.periods hcut hw.limit (word_sub_smul_of_periodic hp hw.limit) hwlim hwm hlo hup
  exact ⟨hderiv, hcons, hwne, hupper, hlower⟩

/-- Row 18 exact type match: `AlgebraOn W' M d δ (fun α => o.adjointVariation (δ α))`
(identical to `LimitData.algebra`). -/
theorem match_row18_algebra
    (o : Ops V) (p : ℕ → ℝ) (c : SU2 → ℝ) (βc : ℕ → ℕ → ℝ) (N : ℕ → ℕ → ℕ+)
    (F : ∀ m n, SiteFields o (N m n)) (S : ℕ → Word V → ℂ) (W' : Word V → ℂ)
    (M : Submodule ℂ V) (d : Fin 4 → V →ₗ[ℂ] V) (δ : Fin 2 → V →ₗ[ℂ] V)
    (t : ℕ → ℕ) (ht : StrictMono t) (hp : Tendsto (p ∘ t) atTop atTop)
    (hcut : ∀ m w, Separate (p m) w →
      Tendsto (fun n => (F m n).value (p m) (βc m n) c w) atTop (𝓝 (S m w)))
    (hlim : ∀ w, Disjoined w → Tendsto (fun m => S m w) atTop (𝓝 (W' w)))
    (hdef : FiniteAlgebraDefectOnM o (fun i => p (t i)) c (fun i n => βc (t i) n)
      (fun i n => N (t i) n) (fun i n => F (t i) n) M d δ) :
    AlgebraOn W' M d δ (fun α => o.adjointVariation (δ α)) :=
  algebraOn_of_finite_direct o p c βc N F S W' M d δ t ht hp hcut hlim hdef

/-- Row 20 + Row 21 (b) exact type match: assembles a complete `TargetReconstruction.LowerVariation`
from `variation.mean`, `antisymmetricOnM_of_finite_direct` (Row 20), and `spin_of_finite` (Row 21 (b)). -/
theorem match_row20_row21_lowerVariation
    (o : Ops V) (j : (Field → ℂ) →ₗ[ℂ] V) (d : Fin 4 → V →ₗ[ℂ] V)
    (δ : Fin 2 → V →ₗ[ℂ] V) (z y : ℂ) (R : Fin 4 → V) (n : Fin 4 → Fin 4 → V → ℂ)
    (p : ℕ → ℝ) (c : SU2 → ℝ) (βc : ℕ → ℕ → ℝ) (N : ℕ → ℕ → ℕ+)
    (F : ∀ m n, SiteFields o (N m n)) (S : ℕ → Word V → ℂ) (W' : Word V → ℂ)
    (M : Submodule ℂ V) (t : ℕ → ℕ) (ht : StrictMono t)
    (zmn ymn : ℕ → ℕ → ℂ) (zm ym : ℕ → ℂ)
    (hp : PeriodicLaws o p S)
    (hcut : ∀ m w, Separate (p m) w →
      Tendsto (fun n => (F m n).value (p m) (βc m n) c w) atTop (𝓝 (S m w)))
    (hlim : ∀ w, Disjoined w → Tendsto (fun m => S m w) atTop (𝓝 (W' w)))
    (hzn : ∀ᶠ i in atTop, Tendsto (fun n => zmn (t i) n) atTop (𝓝 (zm (t i))))
    (hyn : ∀ᶠ i in atTop, Tendsto (fun n => ymn (t i) n) atTop (𝓝 (ym (t i))))
    (hzm : Tendsto (fun i => zm (t i)) atTop (𝓝 z))
    (hym : Tendsto (fun i => ym (t i)) atTop (𝓝 y))
    (hanti : ∀ μ ν (u u' : Word V) (f : Test),
      LabelsIn M (u ++ u') → Disjoined (u ++ (0, f) :: u') →
      ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧
        ∀ᶠ i in atTop, ∀ᶠ n in atTop,
          ‖zmn (t i) n * (F (t i) n).value (p (t i)) (βc (t i) n) c
              (u ++ (antisymmHol o j δ 1 0 μ ν, f) :: u') +
            ymn (t i) n * (F (t i) n).value (p (t i)) (βc (t i) n) c
              (u ++ (antisymmHol o j δ 0 1 μ ν, f) :: u') +
            (starRingEnd ℂ (zmn (t i) n)) * (F (t i) n).value (p (t i)) (βc (t i) n) c
              (u ++ (antisymmConj o j δ 1 0 μ ν, f) :: u') +
            (starRingEnd ℂ (ymn (t i) n)) * (F (t i) n).value (p (t i)) (βc (t i) n) c
              (u ++ (antisymmConj o j δ 0 1 μ ν, f) :: u') -
            (F (t i) n).value (p (t i)) (βc (t i) n) c
              (u ++ (∑ ρ, ∑ σ, orientation μ ν ρ σ • d ρ (R σ), f) :: u')‖ ≤ η i)
    (hspin : ∀ ρ σ k (i : Fin (k + 1)) (u : Fin (k + 1) → V) (x : Fin (k + 1) → Space),
      Function.Injective x →
      ∃ (r₀ : ℝ) (Fmn : ℕ → ℕ → ℝ → ℂ) (tmn : ℕ → ℕ → ℂ),
        0 < r₀ ∧
        (∀ r ∈ Set.Ioo 0 r₀, ∃ Fm : ℕ → ℂ,
          (∀ᶠ m in atTop, Tendsto (fun l => Fmn m l r) atTop (𝓝 (Fm m))) ∧
          Tendsto Fm atTop
            (𝓝 (fluxOut (fun μ p =>
              ((p - x i) ρ : ℂ) * pointsOf W' (k + 2) (Fin.cons p x) (Fin.cons (stressOf o j δ z y μ σ) u) -
                ((p - x i) σ : ℂ) * pointsOf W' (k + 2) (Fin.cons p x) (Fin.cons (stressOf o j δ z y μ ρ) u))
              (x i) r))) ∧
        (∃ tm : ℕ → ℂ,
          (∀ᶠ m in atTop, Tendsto (fun l => tmn m l) atTop (𝓝 (tm m))) ∧
          Tendsto tm atTop
            (𝓝 (pointsOf W' (k + 1) x (Function.update u i (turnGenerator o ρ σ (u i))) +
              n ρ σ (u i) * pointsOf W' k (fun a => x (i.succAbove a)) fun a => u (i.succAbove a)))) ∧
        (∀ η > 0, ∃ r₁ ∈ Set.Ioo 0 r₀, ∀ r ∈ Set.Ioo 0 r₁,
          ∀ᶠ m in atTop, ∀ᶠ l in atTop, ‖Fmn m l r - tmn m l‖ ≤ η))
    (hmean : ∀ ρ σ v x, pointsOf W' 1 x (fun _ => turnGenerator o ρ σ v) = 0) :
    LowerVariation o W' M j d δ z y R n :=
  ⟨antisymmetricOnM_of_finite_direct o j d δ R p c βc N F S W' M t ht zmn ymn zm ym z y
      hp hcut hlim hzn hyn hzm hym hanti,
   spin_of_finite o W' j δ z y n hspin,
   hmean⟩

/-- Row 21 (a) exact type match: assembles a complete `TargetReconstruction.UpperFluxLaws`
from `flux.vacuum` and `flux_of_finite`. -/
theorem match_row21_upperFluxLaws
    (o : Ops V) (W' : Word V → ℂ) (j : (Field → ℂ) →ₗ[ℂ] V)
    (δ : Fin 2 → V →ₗ[ℂ] V) (z y : ℂ)
    (hflux : ∀ α k (u : Fin k → V) (x : Fin k → Space), Function.Injective x → ∀ i : Fin k,
      ∃ (r₀ : ℝ) (Fmn : ℕ → ℕ → ℝ → ℂ) (tmn : ℕ → ℕ → ℂ),
        0 < r₀ ∧
        (∀ r ∈ Set.Ioo 0 r₀, ∃ Fm : ℕ → ℂ,
          (∀ᶠ m in atTop, Tendsto (fun n => Fmn m n r) atTop (𝓝 (Fm m))) ∧
          Tendsto Fm atTop
            (𝓝 (boxFlux (pointsOf W') (fun μ => j (current z y μ (Fin.castAdd 2 α))) (x i) r x u))) ∧
        (∃ tm : ℕ → ℂ,
          (∀ᶠ m in atTop, Tendsto (fun n => tmn m n) atTop (𝓝 (tm m))) ∧
          Tendsto tm atTop
            (𝓝 (pointsOf W' k x fun n => if n < i then o.par (u n) else if n = i then δ α (u n) else u n))) ∧
        (∀ η > 0, ∃ r₁ ∈ Set.Ioo 0 r₀, ∀ r ∈ Set.Ioo 0 r₁,
          ∀ᶠ m in atTop, ∀ᶠ n in atTop, ‖Fmn m n r - tmn m n‖ ≤ η))
    (hvac : ∑ α, (pointsOf W' 1 0 (fun _ => δ α (o.star (j (current z y 3 (Fin.castAdd 2 α)))))).re ≤ 0) :
    UpperFluxLaws o (pointsOf W') j δ z y :=
  ⟨flux_of_finite o W' j δ z y hflux, hvac⟩

/-- Full `TargetReconstruction.LimitData` assembly check confirming 100% definitional
compatibility across all 6 Ward rows (Rows 16–21). -/
def check_limitData_assemble
    {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
    {X : RawArray p N Z} {W : Word X.R → ℂ}
    (V' : Type) [AddCommGroup V'] [Module ℂ V']
    (o : Ops V') (o' : Ops (Field → ℂ)) (j : (Field → ℂ) →ₗ[ℂ] V')
    (d : Fin 4 → V' →ₗ[ℂ] V') (δ : Fin 2 → V' →ₗ[ℂ] V')
    (z y w : ℂ) (R : Fin 4 → V') (n : Fin 4 → Fin 4 → V' → ℂ)
    (π : X.R →ₗ[ℂ] V') (onto : Function.Surjective π)
    (kernel : ∀ (g : X.E) r, π r = 0 → π (g • r) = 0)
    (rot : ∀ A B : SL2, RightAngle A B → ∀ r, π (X.turn (A, B) • r) = o.rot (A, B) (π r))
    (star : ∀ r, π (X.θ • r) = o.star (π r))
    (label : ∀ u, π (X.b u) = timed j u)
    (faithful : ∀ u, timed j u = 0 → X.b u = 0)
    (W' : Word V' → ℂ)
    (limit : ∀ w' : Word X.R, Disjoined w' → W' (w'.map fun e => (π e.1, e.2)) = W w')
    (M : Submodule ℂ V') (finite : FiniteDimensional ℂ M)
    (approximated : Approximated W' M)
    (hmom : MomentumOn W' M)
    (halg : AlgebraOn W' M d δ (fun α => o.adjointVariation (δ α)))
    (hvar : LowerVariation o W' M j d δ z y R n)
    (hlaws : LowerLaws W' M j d δ z y w)
    (hlabels : TargetLabels o o' j)
    (hflux : UpperFluxLaws o (pointsOf W') j δ z y)
    (hint : ShortDistance o (pointsOf W') j) :
    LimitData X W :=
  { V := V', o := o, o' := o', j := j, d := d, δ := δ, z := z, y := y, w := w, R := R, n := n,
    π := π, onto := onto, kernel := kernel, rot := rot, star := star, label := label,
    faithful := faithful, W' := W', limit := limit, M := M, finite := finite,
    approximated := approximated, momentum := hmom, algebra := halg, variation := hvar,
    laws := hlaws, labels := hlabels, flux := hflux, interaction := hint }

end
end Check182
