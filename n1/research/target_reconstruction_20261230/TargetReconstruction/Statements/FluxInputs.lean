import TargetReconstruction.Statements.WardInputs

/-!
# The Ward identity and the charges from the flux around one field: statements

`WardInputs` asks for the Ward identity of the average (`WardLaws`) and for the convergence and the range of the charges in almost every sector (`SectorCurrents`). `FluxInputs` has in their place

* `flux`: the flux of the supercurrent through a small box around one field is the variation of this field. This is what the variation `δ` means (Step 27 (a));
* `vacuum`: one number is zero, the vacuum energy density (Step 30 (a)).

The conservation of the current is in `LabelLaws` already. `WardFromFlux` says that `FluxInputs` gives `WardInputs`, with the same data. It is a closed statement, proved in `FluxInputs.lean`. So nothing of Step 28 is left as an input,
and of Step 29 only the transformation laws in `LabelLaws`.

No estimate at large distance is an input, and the proof needs no mass spectrum and no gap. Let `T` be the theory of the average, or a sector, `S` the current and `Q_R = S⁰(h R)`.

1. *Commutators.* For compact supports and large `R` the graded commutator of `Q_R` with a field `v` is the field `δ α v`: from `flux` and the conservation, by continuation in the time and locality. For products the varied word appears.
   It passes to the sectors by `SectorIdentities`.
2. *The norm of `Q_R Ω`.* Since `S` is odd, `‖Q_R Ω‖² + ‖Q_R* Ω‖²` is the expectation of the anticommutator, `∬ b(x/R) b(y/R) K(x-y) dx dy`, and by locality `K` has compact support. By 1 the integral of `K` is the number in `vacuum`, so it is
   zero. The term of first order is the integral of `b ∂b`, which is zero too. The second order gives `R³ R⁻² = R`. So `‖Q_R Ω‖` and `‖Q_R* Ω‖` are
   at most `C R^(1/2)`. For `e ≠ 0` the norm grows like `R^(3/2)`, and step 4 fails. In almost every sector the number is zero too: it is never negative, since norms are not, and its mean over the sectors is the number of the average.
3. *Means of odd words.* Let `A` be odd with compact supports, and `M` the mean of its translates over a cube of side `n` in space. Translates at a large distance anticommute, so `‖M Ω‖² + ‖M* Ω‖² ≤ C n⁻³`.
4. *`ward`.* The expectation of the varied word of `A` does not change if `A` is replaced by `M`. By 1 it is the expectation of the anticommutator of `Q_R` and `M`, for `R` of the order of `n`, at most `C R^(1/2) n^(-3/2)`. So it is
   zero. By analytic continuation this is `WardLaws.ward`. The flux does not depend on the surface, which gives `WardLaws.rotation`.
5. *`inside`.* By 1 the varied word of a compact word `A` of the target is `Q_R A Ω ∓ A Q_R Ω`, a sum of words of the target. For Schwartz functions it is a limit of such. The same holds for the adjoint.
6. *`charge`.* By 1 what is left is `⟪A Ω, Q_R Ω⟫` with `A` odd and compact. Replace `A` by its mean `M`: this moves the cutoff `b(x/R)` by at most `n`, which costs `C (n/R) R^(1/2)` as in 2, and `‖M Ω‖ ‖Q_R Ω‖` is at most `C n^(-3/2) R^(1/2)`.
   With `n = R^(2/5)` both tend to zero. Schwartz functions are cut off at the distance `R^s` with a small `s > 0`; then 3 holds with `(n/R^s)⁻³`.

Step 1 is Theorem 2 of `overlap_locality_dec26.md`. Steps 2 to 4 are proved in Lean 4.19 for the theories of `GoT` (`Recon.Vac.chargeVacuum`, `Recon.Vac.oddWord`). They replace the estimates of the current at large distance in `overlap_charge_limits_dec26.md` (Lemmas 1 to 3), the bound on small momenta in `overlap_locality_dec26.md` (Lemma 2), and the
complex time profiles.

**No circle.** The proof uses `Euclidean`, so also the rotations of Step 17. A proof of Step 17, or of the forward cone before it, that needs a Ward identity must not take it from here.

This file has definitions only, except for the record `FluxInputs.toWard`.
-/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- **The flux of a current** through the faces of the box `|x_μ - c_μ| ≤ r`, beside the fields `u` at `y`. The current stands to the left of all fields. The weights are those of the real charge: `1` for the time, `-I` for the directions
of space. So for the faces orthogonal to the time this is the charge above the fields minus the charge below them. With these weights the flux of a current with `LabelLaws.conserved` has no sources. -/
def boxFlux (G : Points V) (J : Fin 4 → V) (c : Space) (r : ℝ) {k : ℕ} (y : Fin k → Space) (u : Fin k → V) : ℂ :=
  ∑ μ : Fin 4, (if μ = 3 then 1 else -I) * ∫ p in Set.Icc (fun _ : Fin 3 => -r) fun _ => r,
    (G (k+1) (Fin.cons (c + WithLp.toLp 2 (μ.insertNth r p : Fin 4 → ℝ)) y) (Fin.cons (J μ) u) -
      G (k+1) (Fin.cons (c + WithLp.toLp 2 (μ.insertNth (-r) p : Fin 4 → ℝ)) y) (Fin.cons (J μ) u))

/-- **The variation is the flux**, for the Euclidean correlations of the average at different points. -/
structure FluxLaws (o : Ops V) (G : Points V) (j : (Field → ℂ) →ₗ[ℂ] V) (δ : Fin 2 → V →ₗ[ℂ] V) (z y : ℂ) : Prop where
  /-- The flux of `S_α` around the field `u i`, with the other fields at a distance, is the local field `δ α (u i)` (Step 27 (a), *paper*). The current passes the fields to the left of it, which gives `o.par` there. By conservation the
  flux does not depend on `r` while no other field is in the box, so the limit is also its value.

  For all labels in `V`. In the paper the flux may be a label plus a number. If such numbers occur, take `V` with a label for the constant field `1`; the clause then says nothing about them. -/
  flux : ∀ α k (u : Fin k → V) x, Function.Injective x → ∀ i,
    Tendsto (fun r => boxFlux G (fun μ => j (current z y μ (Fin.castAdd 2 α))) (x i) r x u) (𝓝[>] 0)
      (𝓝 (G k x fun n => if n < i then o.par (u n) else if n = i then δ α (u n) else u n))
  /-- **The vacuum energy density is zero** (Step 30 (a), *paper*): the expectation of the flux of `S_α` around the time component of its adjoint, which is `2 T⁰⁰`. This is the only place where `e = 0` enters. -/
  vacuum : ∀ α, G 1 0 (fun _ => δ α (o.star (j (current z y 3 (Fin.castAdd 2 α))))) = 0

/-- **Inputs with the flux.** The fields are those of `WardInputs`, with `flux` in place of `ward` and `currents`. -/
structure FluxInputs where
  V : Type
  [group : AddCommGroup V]
  [module : Module ℂ V]
  o : Ops V
  o' : Ops (Field → ℂ)
  j : (Field → ℂ) →ₗ[ℂ] V
  d : Fin 4 → V →ₗ[ℂ] V
  δ : Fin 2 → V →ₗ[ℂ] V
  z : ℂ
  y : ℂ
  w : ℂ
  G : Points V
  c : SU2 → ℝ
  N : ℕ → ℕ → ℕ+
  a : ℕ → ℕ → ℝ
  β : ℕ → ℕ → ℝ
  Z : ℕ → ℕ → Matrix Field Field ℂ
  countable : ∃ b : ℕ → V, Submodule.span ℂ (Set.range b) = ⊤
  limit : LatticeLimit G j c N a β Z
  euclidean : Euclidean o G
  labels : TargetLabels o o' j
  laws : LabelLaws G j d δ (fun α => o.adjointVariation (δ α)) z y w
  /-- For the average, before the decomposition into sectors. -/
  flux : FluxLaws o G j δ z y
  /-- As in `Inputs`. -/
  interaction : ∀ (T : Theory V) (hT : Wightman o T), Regular T → Continues T G → (∀ v, IsNull G v → ∀ f, T.field v f = 0) →
    ∀ (S : Type) [MeasurableSpace S] (P : Measure S) (F : S → Theory V), Decomposes o T hT P F →
      ∀ᵐ s ∂P, LogarithmicTwoPoint ((F s).seen j) ∧ WickDefect ((F s).seen j)
attribute [instance] FluxInputs.group FluxInputs.module

/-- The field `currents` of `WardInputs`, for the data of `X`. -/
def FluxInputs.Currents (X : FluxInputs) : Prop :=
  ∀ (T : Theory X.V) (hT : Wightman X.o T), Regular T → Continues T X.G → (∀ v, IsNull X.G v → ∀ f, T.field v f = 0) →
    ∀ (S : Type) [MeasurableSpace S] (P : Measure S) (F : S → Theory X.V), Decomposes X.o T hT P F →
      ∀ᵐ s ∂P, SectorCurrents X.o (F s) X.j X.δ X.z X.y

/-- `WardInputs` with the same data. -/
def FluxInputs.toWard (X : FluxInputs) (h : WardLaws X.o X.G X.δ) (h' : X.Currents) : WardInputs where
  V := X.V
  o := X.o
  o' := X.o'
  j := X.j
  d := X.d
  δ := X.δ
  z := X.z
  y := X.y
  w := X.w
  G := X.G
  c := X.c
  N := X.N
  a := X.a
  β := X.β
  Z := X.Z
  countable := X.countable
  limit := X.limit
  euclidean := X.euclidean
  labels := X.labels
  laws := X.laws
  ward := h
  currents := h'
  interaction := X.interaction

/-- **The inputs with the flux give `WardInputs`**, with the same data (`FluxInputs.toWard`). -/
def WardFromFlux : Prop := ∀ X : FluxInputs, WardLaws X.o X.G X.δ ∧ X.Currents

end
end TargetReconstruction
