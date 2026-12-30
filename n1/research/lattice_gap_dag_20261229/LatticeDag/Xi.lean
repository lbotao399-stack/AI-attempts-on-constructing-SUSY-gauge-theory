import LatticeDag.TwistedReal
import LatticeDag.XiSymmetry

/-!
# The nodes for `ξ ≠ 0` that speak of the lattice P

A lower bound of the pair (`pairLower_of_leaves`), `PlusField` and `PeriodicFunctionalTiny` from leaves about the lattices A and P. They give
`XiNonzero` (`xi_of_lower`) without the upper bound in `PairSaturation` and without the convergence in `PlusInP`.
`EuclideanSymmetry` is in `XiSymmetry.lean`, `AuxiliaryTransfer` in `XiTransfer.lean`; `TwoPointIsXi` is proved in `XiPair.lean`.

The notes have gluino mass zero. Where the trajectory has a residual mass, only the leaf `MassZero` compares the masses. All
other leaves about P compare it with A at mass zero and the renormalization `X.R0`.

`OA` is `n1/research/overlap_adjoint_20261205`, `MG` is `n1/research/mass_gap_20261227`.
-/

noncomputable section

open scoped Topology SchwartzMap InnerProductSpace
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeGap.Xi Function

namespace LatticeDag.Xi

open LatticeDag.FieldNodes

variable {P : Programme}

/-! ## The lower bound of the pair -/

/-- **Leaf.** The vacuum integral of P has a positive real part, and the integral of the pair is at least a constant times it. The constant
depends on neither the period nor the cutoff.
`X.Z` must be the scalar of the notes, and `X.d`, `X.f`, `X.g` must be theirs: first the profiles, then the coupling, then the side in the window (1). No upper bound is asked: only the lower bound is used for `ξ ≠ 0`.
Source: MG Twisted pair (4), blob `0f4334c0`; conditional on the November estimates. Owner: upstream, U14 and U15 (#1700, #1687, #1491).
Closest merged: `XuGap.MagneticGrid.Regularity.physical_response` (#1700): for large periods and all fine cutoffs the vacuum of their P is positive and the
normalized pair is real and above a positive number, but this number may tend to 0 with the cutoff; and `held_ratio`, a ratio with assumed inputs. -/
def TwistedPair (X : Auxiliary P) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ᶠ N in atTop, 0 < (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re ∧
    c * (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re ≤ (pairInt X i N).re

/-- **Node U15**, without the upper bound of `PairSaturation`. The vacuum integral is real by `vacuum_real`. -/
theorem pairLower_of_leaves {X : Auxiliary P} (b : TwistedPair X) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ᶠ N in atTop, c ≤ (X.pair i N X.f X.g).re := by
  obtain ⟨c, c0, b⟩ := b
  refine ⟨c, c0, ?_⟩
  filter_upwards [b] with i hi
  filter_upwards [hi] with N hN
  have vi := vacuum_real (n := X.size N) (P.tr.β i N)
  have ep : X.pair i N X.f X.g = pairInt X i N / ((Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re : ℂ) := by
    rw [show ((Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re : ℂ) = Magnetic.vacuum (X.size N) (P.tr.β i N) 0 from
      Complex.ext rfl (by simp [vi])]; rfl
  rw [ep, Complex.div_ofReal_re, le_div_iff₀ hN.1]
  exact hN.2

/-! ## `PlusField` -/

/-- The bare plus bilinear times the scalar `Z`, minus its mean value, is a renormalized field of A: a multiple of the field
whose label is this bilinear. This is the clause that fixes `Z`. Not a leaf: it follows from the choice of `P.R` and `Z` (`OneMap.plusRenormalized_of_carries`).
Source: OA Running witness (1), (15), (16); OA Schedule older fields (9), Theorem 2; MG Twisted pair (2). Owner: nobody. Closest merged:
`actualFaithfulScalar_point_label`; it assumes the label. -/
def PlusRenormalized (X : Auxiliary P) : Prop :=
  ∀ s : Selection P.R, EnergyZero (P.limit s).T →
    ∃ (c : ℂ) (V : Label), c ≠ 0 ∧ V.1 = c • classicalZero.mkQ plusRaw ∧ PlusInA X s V

/-- **Leaf.** The field `φ` of the multiplet is the field of the plus bilinear, up to a factor.
Source: OA Supercharge algebra (13)-(16); there the factor is one. Owner: nobody. It is a condition on the names of `P.limit` and, with
`PlusRenormalized`, on `P.R` in dimension 3: the fields normalized at a scale mix the two chiralities (OA Running witness (15), (16)), and the label of `φ`
has to go to the pure microscopic plus field. See `Names.lean`. Closest merged: nothing found. -/
def PhiIsPlus (P : Programme) : Prop :=
  ∀ s : Selection P.R, EnergyZero (P.limit s).T → ∀ V : Label, V.1 = classicalZero.mkQ plusRaw →
    ∃ z : ℂ, z ≠ 0 ∧ (P.limit s).read V = z • (P.limit s).T.φ

theorem plusField_of_leaves {X : Auxiliary P} (r : PlusRenormalized X) (p : PhiIsPlus P) : PlusField X := by
  intro s e
  obtain ⟨c, V, c0, hV, h⟩ := r s e
  obtain ⟨z, z0, hz⟩ := p s e (c⁻¹ • V) (by
    rw [Submodule.coe_smul, hV, smul_smul, inv_mul_cancel₀ c0, one_smul])
  refine ⟨c * z, V, mul_ne_zero c0 z0, ?_, h⟩
  rw [mul_smul, ← hz, map_smul, smul_smul, mul_inv_cancel₀ c0, one_smul]

/-! ## `PeriodicFunctional`: A at mass zero -/

/-- The renormalized field of A at mass zero, with the renormalization `X.R0`. -/
def field0 (X : Auxiliary P) (i N : ℕ) (V : Label) (f : Test)
    (U : XuGap.ActualFiniteSU2OverlapU01.Config (P.tr.size i N)) : Obs (P.tr.size i N) :=
  X.R0.smear i N V f U - algebraMap ℂ _ (LatticeGap.expect (P.tr.β i N) 0 (X.R0.smear i N V f))

/-- The correlation functions of A at mass zero. -/
def corr0 (X : Auxiliary P) (i N : ℕ) (l : Word Label) : ℂ :=
  LatticeGap.expect (P.tr.β i N) 0 fun U => (l.map fun p => field0 X i N p.1 p.2 U).prod

/-- `IsLimitA` at mass zero, with `Tiny`. -/
def IsLimit0 (X : Auxiliary P) (s : Selection P.R) (q e : ℕ → ℕ) (ω : Word (P.limit s).T.L → ℂ) : Prop :=
  ∀ l : Word Label, SepA (tests l) →
    Tiny fun i N => corr0 X (s.p (q i)) (s.c (e N)) l - ω (l.map fun p => ((P.limit s).read p.1, p.2))

/-- `PlusInA` at mass zero, with `Tiny`. -/
def PlusIn0 (X : Auxiliary P) (s : Selection P.R) (V : Label) : Prop :=
  ∀ (f : Test) (l : Word Label), SepA (f :: tests l) →
    Tiny fun i N => LatticeGap.expect (P.tr.β (s.p i) (s.c N)) 0
        (fun U => (plusSmear X (s.p i) (s.c N) f U - algebraMap ℂ _ (LatticeGap.expect (P.tr.β (s.p i) (s.c N)) 0
            (plusSmear X (s.p i) (s.c N) f))) * (l.map fun p => field0 X (s.p i) (s.c N) p.1 p.2 U).prod) -
      corr0 X (s.p i) (s.c N) ((V, f) :: l)

/-- **Leaf.** The limits of A at the residual mass, with `P.R`, are those at mass zero, with `X.R0`. If the trajectory is massless this
is proved (`massZero_of_massless`). `MassComparison` in `Bounds.lean` compares the same two lattices with bounds uniform in the tests.
Source: #1628 `mass_gap_d01_common_residual_trajectory_20261229/products.md` §4 (4), `limits.md` §1; conditional. The second clause is not
written there. Owner: D01. No Lean. -/
structure MassZero (X : Auxiliary P) : Prop where
  words : ∀ (s : Selection P.R) (l : Word Label), SepA (tests l) →
    Tiny fun i N => corr0 X (s.p i) (s.c N) l - corrA P.R (s.p i) (s.c N) l
  plus : ∀ (s : Selection P.R) (V : Label), PlusInA X s V → PlusIn0 X s V

theorem corr0_eq {X : Auxiliary P} (h : P.tr.Massless) (i N : ℕ) (l : Word Label) : corr0 X i N l = corrA P.R i N l := by
  simp only [corr0, corrA, field0, Renormalization.field, X.R0_massless h, h i N]

theorem massZero_of_massless {X : Auxiliary P} (h : P.tr.Massless) : MassZero X where
  words s l _ := by simpa only [corr0_eq h, sub_self] using tiny_of_iterLim (iterLim_const 0)
  plus s V hV f l hl := by
    have := tiny_of_iterLim (hV f l hl)
    simp only [sub_zero] at this
    simp only [corr0, field0, X.R0_massless h]
    simpa only [plusA, corrA, Renormalization.field, h _ _] using this

/-! ## The leaves about P -/

/-- All separated words of A and of P converge along `q`, `e`. -/
structure Converges (X : Auxiliary P) (s : Selection P.R) (q e : ℕ → ℕ) : Prop where
  wordsA : ∀ l : Word Label, SepA (tests l) → ∃ c, IterLim (fun i N => corrA P.R (s.p (q i)) (s.c (e N)) l) c
  words : ∀ l : Word Label, SepP X.d (tests l) → ∃ c, IterLim (fun i N => X.corr (s.p (q i)) (s.c (e N)) l) c

/-- **Step, proved from the choice of the renormalization (`OneMap.latticeParity_of_covariant`).** A label that is even (odd) in the limit of A has a representative whose renormalized polynomials have only words with an
even (odd) number of gluinos, on each lattice. `V` and `V'` have the same field in the limit.
It is a condition on the choice of the renormalization: `X.R0.ren` must not mix the two kinds of polynomials. The lattice actions and
weights are invariant under `ψ → -ψ`, so such a choice is possible, and `V'` is the even (odd) part of `V`. The rest of the exact algebra
of P is proved in `PeriodicAlgebra.lean`. The parity of the limit may be trivial on a label that vanishes there, so the exchange rule on
the lattice cannot be claimed for `V` itself. The label `V'` may have a larger dimension than `V`.
Source: no note writes it. `periodic.md` of #1767 gives the sign rule for fields of definite parity, but not that such a representative exists. Owner: nobody. Closest merged: nothing. For A the same condition is a part
of `Conventions` (clause `parity`) in `Bounds.lean`. -/
structure LatticeParity (X : Auxiliary P) : Prop where
  even : ∀ s : Selection P.R, EnergyZero (P.limit s).T → ∀ V : Label, (P.limit s).T.par ((P.limit s).read V) = (P.limit s).read V →
    ∃ V' : Label, (P.limit s).read V' = (P.limit s).read V ∧ ∀ i N γ, X.R0.ren i N V' γ ∈ Exchange.RawPar 0
  odd : ∀ s : Selection P.R, EnergyZero (P.limit s).T → ∀ V : Label, (P.limit s).T.par ((P.limit s).read V) = -(P.limit s).read V →
    ∃ V' : Label, (P.limit s).read V' = (P.limit s).read V ∧ ∀ i N γ, X.R0.ren i N V' γ ∈ Exchange.RawPar 1

/-- **Leaf.** The separated correlation functions of P are bounded, with finitely many derivatives of each test function. The words are
divided by the vacuum integral, so its lower bound relative to the numerators is a part of this leaf (`TwistedPair` gives only that it is positive).
The cutoff may depend on the tests here. That is all our proof needs; the note's threshold depends only on the compact sets.
Source: MG Periodic functional §3 with (1), (4), (5). Owner: upstream, U16. Closest merged: `actual_ordered_centered_quotient`; it takes the
bound as a hypothesis. -/
def PeriodicBound (X : Auxiliary P) : Prop :=
  ∀ (k : ℕ) (V : Fin k → Label) (K : Fin k → Set E4), (∀ j, IsCompact (K j)) →
    (∀ f : Fin k → Test, (∀ j, tsupport (f j) ⊆ K j) → SepP X.d (List.ofFn f)) →
    ∃ (C : ℝ) (t : Finset (ℕ × ℕ)), ∀ᶠ i in atTop, ∀ f : Fin k → Test, (∀ j, tsupport (f j) ⊆ K j) → ∀ᶠ N in atTop,
      ‖X.corr i N (List.ofFn fun j => (V j, f j))‖ ≤ C * ∏ j, t.sup (schwartzSeminormFamily ℂ E4 ℂ) (f j)

/-- **Leaf.** Along a further choice of cutoffs and periods all separated words of A and of P converge.
Source: MG Periodic functional §1, assertion 1, and §3. Owner: upstream, U16. Closest merged: `bounded_complex_tests`, applied in
`Map/PeriodicExtraction.lean` to countably many words. For the words of P it should follow from `PeriodicBound`, `Periodic.corr_label`
and `corr_test`, with `Compact.diag`, `extend` and `separable`, once the cutoff in that bound does not depend on the tests. For the words of A with supports that are separated but not ordered in time no leaf
gives a bound that is uniform in the test functions. -/
def PeriodicLimits (X : Auxiliary P) : Prop :=
  ∀ s : Selection P.R, EnergyZero (P.limit s).T → ∃ q e : ℕ → ℕ, StrictMono q ∧ StrictMono e ∧ Converges X s q e

/-- **Leaf.** The limit of P is local: a derivative of a field is a field, a translation that keeps the supports in the cube does not change the limit, and a
test function may be moved by a period.
Source: MG Periodic functional §1, assertion 1, and the end of §3; for `der` OA Field equations, Corollary 1, with the caveat of
`FieldNodes.Derivatives` about the choice of the fields. Owner: upstream, U16. Closest merged: `PeriodicRows.descend`. -/
structure PeriodicLocal (X : Auxiliary P) (E : Euclid P) : Prop where
  der : ∀ (s : Selection P.R) (q e : ℕ → ℕ), EnergyZero (P.limit s).T → StrictMono q → StrictMono e → Converges X s q e →
    ∀ (l₁ l₂ : Word Label) (V : Label) (μ : Fin 4) (f : Test), SepP X.d (tests (l₁ ++ (V, f) :: l₂)) →
      Tiny fun i N => X.corr (s.p (q i)) (s.c (e N)) (l₁ ++ ((E.o s).der μ V, f) :: l₂) +
        X.corr (s.p (q i)) (s.c (e N)) (l₁ ++ (V, partialT μ f) :: l₂)
  translate : ∀ (s : Selection P.R) (q e : ℕ → ℕ), EnergyZero (P.limit s).T → StrictMono q → StrictMono e → Converges X s q e →
    ∀ (v : E4) (l l' : Word Label), List.Forall₂ (fun p q => q.1 = p.1 ∧ ∀ x, q.2 (x + v) = p.2 x) l l' →
      SepP X.d (tests l) → SepP X.d (tests l') →
      Tiny fun i N => X.corr (s.p (q i)) (s.c (e N)) l' - X.corr (s.p (q i)) (s.c (e N)) l
  period : ∀ (s : Selection P.R) (q e : ℕ → ℕ), EnergyZero (P.limit s).T → StrictMono q → StrictMono e → Converges X s q e →
    ∀ (l₁ l₂ : Word Label) (V : Label) (f f' : Test) (k : Fin 4 → ℤ) (v : E4), (∀ μ, v μ = X.d * k μ) →
      (∀ x, f' (x + v) = f x) → SepP X.d (tests (l₁ ++ (V, f) :: l₂)) → SepP X.d (tests (l₁ ++ (V, f') :: l₂)) →
      Tiny fun i N => X.corr (s.p (q i)) (s.c (e N)) (l₁ ++ (V, f') :: l₂) -
        X.corr (s.p (q i)) (s.c (e N)) (l₁ ++ (V, f) :: l₂)

/-- **Leaf.** A label that vanishes in the limit of A vanishes in the limit of P. This is asked for the one renormalization `X.R0`, so it is also a
condition on its choice: a finite change of a renormalized field that is 0 on A must be 0 on P. The identity is no `Label`, so a nonzero mean value on P of a field that is 0 on
A is no counterexample: such a field is a multiple of the field equations.
Source: MG Periodic functional §1, assertion 2, and §4 (7); `periodic.md` of #1767 assumes it and draws the descent to the quotient. Owner: upstream, U16. Closest merged: `PeriodicRows.descend` and
`actual_ordered_centered_quotient`; they assume the field equations with small remainders. -/
def NullInP (X : Auxiliary P) : Prop :=
  ∀ (s : Selection P.R) (q e : ℕ → ℕ), EnergyZero (P.limit s).T → StrictMono q → StrictMono e → Converges X s q e →
    ∀ (l₁ l₂ : Word Label) (V : Label) (f : Test), (P.limit s).read V = 0 → SepP X.d (tests (l₁ ++ (V, f) :: l₂)) →
      Tiny fun i N => X.corr (s.p (q i)) (s.c (e N)) (l₁ ++ (V, f) :: l₂)

/-- **Leaf.** A and P have the same short-distance expansion of a pair, with the same field and the same number. Both have mass zero and
the renormalization `X.R0`.
Source: MG Periodic functional §1, assertion 3, and §5 (9)-(11). Owner: upstream, U16. Closest merged: nothing for (9). -/
def SameExpansion (X : Auxiliary P) : Prop :=
  ∀ (s : Selection P.R) (q e : ℕ → ℕ) (ω ν : Word (P.limit s).T.L → ℂ), EnergyZero (P.limit s).T →
    Surjective (P.limit s).read → StrictMono q → StrictMono e → IsLimit0 X s q e ω → IsLimitP X s q e ν →
    ∃ r : ℕ → ℝ, (∀ j, 0 < r j) ∧ Tendsto r atTop (𝓝 0) ∧ CommonExpansion (P.limit s).T X.d ω ν r

/-- **Leaf.** If the plus bilinear times `Z` is the field `V` in A at mass zero, it is this field in P, for the pair.
Source: MG Periodic functional §4 (7), (8) with OA Schedule older fields (9), Theorem 2. Owner: upstream, U16. Closest merged:
`actual_ordered_centered_quotient`. -/
def PlusCarried (X : Auxiliary P) : Prop :=
  ∀ (s : Selection P.R) (q e : ℕ → ℕ), EnergyZero (P.limit s).T → StrictMono q → StrictMono e → Converges X s q e →
    ∀ V : Label, PlusIn0 X s V → ∀ f g : Test, SepP X.d [f, g] →
      Tiny fun i N => X.pair (s.p (q i)) (s.c (e N)) f g - X.corr (s.p (q i)) (s.c (e N)) [(V, f), (V, g)]

/-! ## More about limits -/

theorem _root_.LatticeGap.Xi.IterLim.mul_left {F : ℕ → ℕ → ℂ} {c : ℂ} (h : IterLim F c) (z : ℂ) : IterLim (fun i N => z * F i N) (z * c) := by
  obtain ⟨b, h1, h2⟩ := h
  exact ⟨fun i => z * b i, h1.mono fun i h => h.const_mul z, h2.const_mul z⟩

theorem _root_.LatticeGap.Xi.IterLim.congr_ev {F G : ℕ → ℕ → ℂ} {c : ℂ} (h : IterLim F c) (e : ∀ᶠ i in atTop, ∀ᶠ N in atTop, F i N = G i N) :
    IterLim G c := by
  obtain ⟨b, h1, h2⟩ := h
  exact ⟨b, (h1.and e).mono fun i h => h.1.congr' h.2, h2⟩

theorem _root_.LatticeGap.Xi.IterLim.norm_le {F : ℕ → ℕ → ℂ} {c : ℂ} {B : ℝ} (h : IterLim F c) (e : ∀ᶠ i in atTop, ∀ᶠ N in atTop, ‖F i N‖ ≤ B) :
    ‖c‖ ≤ B := by
  obtain ⟨b, h1, h2⟩ := h
  exact le_of_tendsto h2.norm ((h1.and e).mono fun i h => le_of_tendsto h.1.norm h.2)

/-! ## The functional of A -/

/-- The limit of A as a function of words. -/
def omegaOf {T : Theory} (K : Ker T.L) (l : Word T.L) : ℂ :=
  ∫ x : Fin l.length → E4, K l.length x (fun j => (l.get j).1) * ∏ j, (l.get j).2 (x j)

theorem limitA {E : Euclid P} (sw : SeparatedWords P E) (s : Selection P.R)
    (B : Built s.S (E.G s) (E.o s) (P.limit s)) {q e : ℕ → ℕ} (hq : StrictMono q) (he : StrictMono e)
    (cv : ∀ l : Word Label, SepA (tests l) → ∃ c, IterLim (fun i N => corrA P.R (s.p (q i)) (s.c (e N)) l) c) :
    IsLimitA s q e (omegaOf (kernelOf (E.G s) (P.limit s) B.onto)) := by
  intro l hl
  have hw : Sp fun j => (l.get j).2 := (sepA_tests l.get).1 (by rwa [List.ofFn_get])
  have ht := (sw s l.length (fun j => (l.get j).1) (fun j => (l.get j).2) hw).sub hq he
  obtain ⟨c, h⟩ := cv l hl
  have h1 : ∀ i N, corrA P.R i N l = P.R.corr i N (fun j => (l.get j).1) fun j => (l.get j).2 := fun i N => by
    rw [← corrA_ofFn]; congr 1; exact (List.ofFn_get l).symm
  simp only [h1] at h ⊢
  rw [eq_of_tiny h (iterLim_const _) ht] at h
  convert h using 1
  have key : ∀ (m : Word (P.limit s).T.L) (k : ℕ) (w : Fin k → (P.limit s).T.L × Test), m = List.ofFn w →
      omegaOf (kernelOf (E.G s) (P.limit s) B.onto) m =
        ∫ x : Fin k → E4, kernelOf (E.G s) (P.limit s) B.onto k x (fun j => (w j).1) * ∏ j, (w j).2 (x j) := by
    intro m k w hm
    have hk : m.length = k := by rw [hm, List.length_ofFn]
    subst hk
    have : w = m.get := (List.ofFn_injective (hm.symm.trans (List.ofFn_get m).symm))
    subst this; rfl
  rw [key _ l.length (fun j => ((P.limit s).read (l.get j).1, (l.get j).2)) (by
    conv_lhs => rw [← List.ofFn_get l, List.map_ofFn]
    rfl)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : Injective x
  · exact congrArg (· * _) (kernel_read B hx fun j => (l.get j).1)
  · simp only [prod_noninj hw hx, mul_zero]

/-! ## The functional of P -/

section P
variable {X : Auxiliary P} {s : Selection P.R} {q e : ℕ → ℕ}

/-- Labels of the limit theory for a word of labels. -/
def rd (s : Selection P.R) (l : Word Label) : Word (P.limit s).T.L := l.map fun p => ((P.limit s).read p.1, p.2)

theorem rd_cons (V : Label) (f : Test) (l : Word Label) : rd s ((V, f) :: l) = ((P.limit s).read V, f) :: rd s l := rfl
theorem rd_append (l l' : Word Label) : rd s (l ++ l') = rd s l ++ rd s l' := List.map_append
theorem tests_rd (l : Word Label) : tests (rd s l) = tests l := by simp [tests, rd, Function.comp_def]

theorem lift_word (onto : Surjective (P.limit s).read) (w : Word (P.limit s).T.L) : ∃ l, rd s l = w := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons p w ih =>
    obtain ⟨l, rfl⟩ := ih
    obtain ⟨V, hV⟩ := onto p.1
    exact ⟨(V, p.2) :: l, by rw [rd_cons, hV]⟩

/-- Words with the same labels in the limit theory have the same limit. -/
theorem same_labels (a : ∀ i N (l₁ l₂ : Word Label) (V W : Label) (c : ℂ) (f : Test),
      X.corr i N (l₁ ++ (c • V + W, f) :: l₂) = c * X.corr i N (l₁ ++ (V, f) :: l₂) + X.corr i N (l₁ ++ (W, f) :: l₂))
    (z : ∀ (l₁ l₂ : Word Label) (V : Label) (f : Test), (P.limit s).read V = 0 → SepP X.d (tests (l₁ ++ (V, f) :: l₂)) →
      IterLim (fun i N => X.corr (s.p (q i)) (s.c (e N)) (l₁ ++ (V, f) :: l₂)) 0) :
    ∀ (l l' l₁ : Word Label), rd s l = rd s l' → SepP X.d (tests (l₁ ++ l)) →
      IterLim (fun i N => X.corr (s.p (q i)) (s.c (e N)) (l₁ ++ l) - X.corr (s.p (q i)) (s.c (e N)) (l₁ ++ l')) 0 := by
  intro l
  induction l with
  | nil =>
    intro l' l₁ h _
    have : l' = [] := by simpa [rd] using h.symm
    subst this; simpa using iterLim_const 0
  | cons p l ih =>
    intro l' l₁ h hs
    obtain ⟨V, f⟩ := p
    match l', h with
    | (V', f') :: l', h =>
      rw [rd_cons, rd_cons, List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨hV, rfl⟩, h⟩ := h
      have h1 := z l₁ l (V - V') f (by rw [map_sub, hV, sub_self]) (by simpa [tests] using hs)
      have h2 := ih l' (l₁ ++ [(V', f)]) h (by simpa [tests] using hs)
      have h3 := h1.add h2
      rw [add_zero] at h3
      refine h3.congr_ev (Eventually.of_forall fun i => Eventually.of_forall fun N => ?_)
      have := a (s.p (q i)) (s.c (e N)) l₁ l (V - V') V' 1 f
      rw [one_smul, one_mul, sub_add_cancel] at this
      simp only [List.append_assoc, List.singleton_append]
      rw [this]; ring

theorem support_comb (c : ℂ) (f g : Test) : tsupport (c • f + g : Test) ⊆ tsupport f ∪ tsupport g := by
  refine closure_minimal (fun x hx => ?_) ((isClosed_tsupport f).union (isClosed_tsupport g))
  by_contra n
  rw [Set.mem_union, not_or] at n
  refine hx ?_
  rw [SchwartzMap.add_apply, SchwartzMap.smul_apply, image_eq_zero_of_nmem_tsupport n.1, image_eq_zero_of_nmem_tsupport n.2]
  simp

theorem sepP_comb {d : ℝ} {l₁ l₂ : Word Label} {V : Label} {c : ℂ} {f g : Test} (hf : SepP d (tests (l₁ ++ (V, f) :: l₂)))
    (hg : SepP d (tests (l₁ ++ (V, g) :: l₂))) : SepP d (tests (l₁ ++ (V, c • f + g) :: l₂)) := by
  have u := support_comb c f g
  simp only [SepP, tests, List.map_append, List.map_cons, List.pairwise_append, List.pairwise_cons, List.mem_append,
    List.mem_cons] at hf hg ⊢
  obtain ⟨f1, f2, ⟨f3, f4⟩, f5⟩ := hf
  obtain ⟨g1, -, ⟨g3, -⟩, g5⟩ := hg
  refine ⟨?_, f2, ⟨fun a ha x hx y hy => ?_, f4⟩, fun a ha b hb x hx y hy => ?_⟩
  · rintro h (hh | rfl | hh)
    · exact f1 h (Or.inl hh)
    · have cf := f1 f (Or.inr (Or.inl rfl))
      have cg := g1 g (Or.inr (Or.inl rfl))
      exact ⟨(cf.1.isCompact.union cg.1.isCompact).of_isClosed_subset (isClosed_tsupport _) u, u.trans (Set.union_subset cf.2 cg.2)⟩
    · exact f1 h (Or.inr (Or.inr hh))
  · rcases u hx with h | h
    · exact f3 a ha x h y hy
    · exact g3 a ha x h y hy
  · rcases hb with rfl | hb
    · rcases u hy with h | h
      · exact f5 a ha f (Or.inl rfl) x hx y h
      · exact g5 a ha g (Or.inl rfl) x hx y h
    · exact f5 a ha b (Or.inr hb) x hx y hy

theorem tsupport_partialT (μ : Fin 4) (f : Test) : tsupport (partialT μ f) ⊆ tsupport f := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport f)
  refine support_fderiv_subset ℝ (f := f) fun h => hx ?_
  change (fderiv ℝ f x) (EuclideanSpace.single μ 1) = 0
  rw [h]; rfl

theorem sepP_shrink {d : ℝ} {l₁ l₂ : Word Label} {V W : Label} {f g : Test} (c : tsupport g ⊆ tsupport f)
    (hf : SepP d (tests (l₁ ++ (V, f) :: l₂))) : SepP d (tests (l₁ ++ (W, g) :: l₂)) := by
  simp only [SepP, tests, List.map_append, List.map_cons, List.pairwise_append, List.pairwise_cons, List.mem_append,
    List.mem_cons] at hf ⊢
  obtain ⟨f1, f2, ⟨f3, f4⟩, f5⟩ := hf
  refine ⟨?_, f2, ⟨fun a ha x hx y hy => f3 a ha x (c hx) y hy, f4⟩, fun a ha b hb x hx y hy => ?_⟩
  · rintro h (hh | rfl | hh)
    · exact f1 h (Or.inl hh)
    · have cf := f1 f (Or.inr (Or.inl rfl))
      exact ⟨cf.1.isCompact.of_isClosed_subset (isClosed_tsupport _) c, c.trans cf.2⟩
    · exact f1 h (Or.inr (Or.inr hh))
  · rcases hb with rfl | hb
    · exact f5 a ha f (Or.inl rfl) x hx y (c hy)
    · exact f5 a ha b (Or.inr hb) x hx y hy

theorem apart_symm {d : ℝ} {x y : E4} (h : Apart d x y) : Apart d y x := by
  intro k
  obtain ⟨μ, hμ⟩ := h (-k)
  exact ⟨μ, fun e => hμ (by rw [e]; simp)⟩

theorem sepP_swap {d : ℝ} {l₁ l₂ : Word Label} {V W : Label} {f g : Test}
    (h : SepP d (tests (l₁ ++ (V, f) :: (W, g) :: l₂))) : SepP d (tests (l₁ ++ (W, g) :: (V, f) :: l₂)) := by
  have p : (tests (l₁ ++ (V, f) :: (W, g) :: l₂)).Perm (tests (l₁ ++ (W, g) :: (V, f) :: l₂)) := by
    simp only [tests, List.map_append, List.map_cons]
    exact (List.Perm.swap _ _ _).append_left _
  exact ⟨fun f hf => h.1 f (p.mem_iff.2 hf), (p.pairwise_iff fun {a b} h x hx y hy => apart_symm (h y hy x hx)).1 h.2⟩

theorem lift_forall (l : Word Label) (v : E4) : ∀ l' : Word (P.limit s).T.L,
    List.Forall₂ (fun p q => q.1 = p.1 ∧ ∀ x, q.2 (x + v) = p.2 x) (rd s l) l' →
      ∃ m, rd s m = l' ∧ List.Forall₂ (fun p q => q.1 = p.1 ∧ ∀ x, q.2 (x + v) = p.2 x) l m := by
  induction l with
  | nil => intro l' h; cases h; exact ⟨[], rfl, .nil⟩
  | cons p l ih =>
    intro l' h
    obtain ⟨V, f⟩ := p
    rw [rd_cons] at h
    cases h with
    | @cons _ b _ m h1 h2 =>
      obtain ⟨m', rfl, h3⟩ := ih m h2
      obtain ⟨W, g⟩ := b
      obtain ⟨h4, h5⟩ := h1
      simp only at h4 h5
      subst h4
      exact ⟨(V, g) :: m', rfl, .cons ⟨rfl, h5⟩ h3⟩

/-- The limit of P is a function of the labels of the limit theory. -/
theorem exists_nu (onto : Surjective (P.limit s).read) (cv : Converges X s q e)
    (z : ∀ (l₁ l₂ : Word Label) (V : Label) (f : Test), (P.limit s).read V = 0 → SepP X.d (tests (l₁ ++ (V, f) :: l₂)) →
      IterLim (fun i N => X.corr (s.p (q i)) (s.c (e N)) (l₁ ++ (V, f) :: l₂)) 0) : ∃ ν, IsLimitP X s q e ν := by
  classical
  choose L hL using lift_word (s := s) onto
  refine ⟨fun w => if h : SepP X.d (tests (L w)) then (cv.words _ h).choose else 0, fun l hl => ?_⟩
  change IterLim _ ((fun w => if h : SepP X.d (tests (L w)) then (cv.words _ h).choose else 0) (rd s l))
  have h : SepP X.d (tests (L (rd s l))) := by rwa [← tests_rd (s := s), hL, tests_rd]
  have h1 := same_labels (Periodic.corr_label X) z l (L (rd s l)) [] (hL _).symm (by simpa using hl)
  have h2 := h1.add (cv.words _ h).choose_spec
  simp only [dif_pos h]
  rw [zero_add] at h2
  exact h2.congr_ev (Eventually.of_forall fun i => Eventually.of_forall fun N => by simp)

/-- In the limit of P an even field exchanges with every field. -/
theorem rules_even (onto : Surjective (P.limit s).read) (e0 : EnergyZero (P.limit s).T) (al : LatticeParity X)
    {ν : Word (P.limit s).T.L → ℂ}
    (h : ∀ l, SepP X.d (tests l) → IterLim (fun i N => X.corr (s.p (q i)) (s.c (e N)) l) (ν (rd s l)))
    {w₁ w₂ : Word (P.limit s).T.L} {V W : (P.limit s).T.L} {f g : Test} (hd : SepP X.d (tests (w₁ ++ (V, f) :: (W, g) :: w₂)))
    (hV : (P.limit s).T.par V = V) : ν (w₁ ++ (V, f) :: (W, g) :: w₂) = ν (w₁ ++ (W, g) :: (V, f) :: w₂) := by
  obtain ⟨l₁, rfl⟩ := lift_word (s := s) onto w₁
  obtain ⟨l₂, rfl⟩ := lift_word (s := s) onto w₂
  obtain ⟨V, rfl⟩ := onto V
  obtain ⟨W, rfl⟩ := onto W
  obtain ⟨V', hr, pV⟩ := al.even s e0 V hV
  rw [← hr] at hd ⊢
  rw [← rd_cons, ← rd_cons, ← rd_append, tests_rd] at hd
  have a := h _ hd
  have b := h _ (sepP_swap hd)
  simp only [rd_append, rd_cons] at a b
  exact a.unique (b.congr_ev (Eventually.of_forall fun i => Eventually.of_forall fun N =>
    (Periodic.corr_even pV _ _ l₁ l₂ W f g).symm))

/-- In the limit of P two odd fields exchange with a minus sign. -/
theorem rules_odd (onto : Surjective (P.limit s).read) (e0 : EnergyZero (P.limit s).T) (al : LatticeParity X)
    {ν : Word (P.limit s).T.L → ℂ}
    (h : ∀ l, SepP X.d (tests l) → IterLim (fun i N => X.corr (s.p (q i)) (s.c (e N)) l) (ν (rd s l)))
    {w₁ w₂ : Word (P.limit s).T.L} {V W : (P.limit s).T.L} {f g : Test} (hd : SepP X.d (tests (w₁ ++ (V, f) :: (W, g) :: w₂)))
    (hV : (P.limit s).T.par V = -V) (hW : (P.limit s).T.par W = -W) :
    ν (w₁ ++ (V, f) :: (W, g) :: w₂) = -ν (w₁ ++ (W, g) :: (V, f) :: w₂) := by
  obtain ⟨l₁, rfl⟩ := lift_word (s := s) onto w₁
  obtain ⟨l₂, rfl⟩ := lift_word (s := s) onto w₂
  obtain ⟨V, rfl⟩ := onto V
  obtain ⟨W, rfl⟩ := onto W
  obtain ⟨V', hr, pV⟩ := al.odd s e0 V hV
  obtain ⟨W', hr', pW⟩ := al.odd s e0 W hW
  rw [← hr, ← hr'] at hd ⊢
  rw [← rd_cons, ← rd_cons, ← rd_append, tests_rd] at hd
  have a := h _ hd
  have b := (h _ (sepP_swap hd)).mul_left (-1)
  simp only [rd_append, rd_cons] at a b
  rw [neg_one_mul] at b
  exact a.unique (b.congr_ev (Eventually.of_forall fun i => Eventually.of_forall fun N => by
    rw [neg_one_mul]; exact (Periodic.corr_odd pV pW _ _ l₁ l₂ f g).symm))

theorem rulesP {E : Euclid P} (B : Built s.S (E.G s) (E.o s) (P.limit s)) (e0 : EnergyZero (P.limit s).T) (hq : StrictMono q)
    (he : StrictMono e) (pair : TwistedPair X) (al : LatticeParity X) (bd : PeriodicBound X) (lo : PeriodicLocal X E)
    (cv : Converges X s q e) {ν : Word (P.limit s).T.L → ℂ} (h : IsLimitP X s q e ν) :
    Rules (P.limit s).T (SepP X.d) ν ∧ Periodic (P.limit s).T X.d ν := by
  have h' : ∀ l, SepP X.d (tests l) → IterLim (fun i N => X.corr (s.p (q i)) (s.c (e N)) l) (ν (rd s l)) := h
  have lw := lift_word (s := s) B.onto
  have ti : Tendsto (fun i => s.p (q i)) atTop atTop := s.hp.tendsto_atTop.comp hq.tendsto_atTop
  have tn : Tendsto (fun i => s.c (e i)) atTop atTop := s.hc.tendsto_atTop.comp he.tendsto_atTop
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have h1 := h' [] ⟨by simp [tests], by simp [tests]⟩
    refine h1.unique ((iterLim_const 1).congr_ev ?_)
    obtain ⟨c, c0, hh⟩ := pair
    refine (ti.eventually hh).mono fun i hi => (tn.eventually hi).mono fun N hN => ?_
    refine (Magnetic.expect_one _ _ fun z => ?_).symm
    have := hN.1
    rw [z, Complex.zero_re] at this
    exact lt_irrefl _ this
  · intro w₁ w₂ V W c f hd
    obtain ⟨l₁, rfl⟩ := lw w₁
    obtain ⟨l₂, rfl⟩ := lw w₂
    obtain ⟨V, rfl⟩ := B.onto V
    obtain ⟨W, rfl⟩ := B.onto W
    rw [← map_smul, ← map_add, ← rd_cons, ← rd_cons, ← rd_cons, ← rd_append, ← rd_append, ← rd_append]
    rw [← rd_cons, ← rd_append, tests_rd] at hd
    have a := h' (l₁ ++ (c • V + W, f) :: l₂) (sepP_shrink subset_rfl hd)
    have b := h' (l₁ ++ (W, f) :: l₂) (sepP_shrink subset_rfl hd)
    exact a.unique ((((h' _ hd).mul_left c).add b).congr_ev
      (Eventually.of_forall fun i => Eventually.of_forall fun N => (Periodic.corr_label X _ _ l₁ l₂ V W c f).symm))
  · intro w₁ w₂ V c f g hf hg
    obtain ⟨l₁, rfl⟩ := lw w₁
    obtain ⟨l₂, rfl⟩ := lw w₂
    obtain ⟨V, rfl⟩ := B.onto V
    rw [← rd_cons, ← rd_cons, ← rd_cons, ← rd_append, ← rd_append, ← rd_append]
    rw [← rd_cons, ← rd_append, tests_rd] at hf hg
    exact (h' _ (sepP_comb hf hg)).unique ((((h' _ hf).mul_left c).add (h' _ hg)).congr_ev
      (Eventually.of_forall fun i => Eventually.of_forall fun N => (Periodic.corr_test X _ _ l₁ l₂ V c f g).symm))
  · exact fun _ _ _ _ _ _ hd hV => rules_even B.onto e0 al h' hd hV
  · exact fun _ _ _ _ _ _ hd hV hW => rules_odd B.onto e0 al h' hd hV hW
  · intro w₁ w₂ V μ f hd
    obtain ⟨l₁, rfl⟩ := lw w₁
    obtain ⟨l₂, rfl⟩ := lw w₂
    obtain ⟨V, rfl⟩ := B.onto V
    rw [B.der, ← rd_cons, ← rd_cons, ← rd_append, ← rd_append]
    rw [← rd_cons, ← rd_append, tests_rd] at hd
    have a := (h' (l₁ ++ ((E.o s).der μ V, f) :: l₂) (sepP_shrink subset_rfl hd)).add
      (h' (l₁ ++ (V, partialT μ f) :: l₂) (sepP_shrink (tsupport_partialT μ f) hd))
    exact eq_neg_of_add_eq_zero_left (a.unique (iterLim_of_tiny (lo.der s q e e0 hq he cv l₁ l₂ V μ f hd) a))
  · intro v w w' hw d1 d2
    obtain ⟨l, rfl⟩ := lw w
    obtain ⟨l', rfl, hl⟩ := lift_forall l v w' hw
    rw [tests_rd] at d1 d2
    exact eq_of_tiny (h' _ d2) (h' _ d1) (lo.translate s q e e0 hq he cv v l l' hl d1 d2)
  · intro k V K hK hd
    choose V' hV using fun j => B.onto (V j)
    obtain ⟨C, t, hb⟩ := bd k V' K hK hd
    refine ⟨C, t, fun f hf => ?_⟩
    have e1 : (List.ofFn fun j => (V j, f j)) = rd s (List.ofFn fun j => (V' j, f j)) := by
      rw [rd, List.map_ofFn]; congr 1; funext j; simp [hV]
    have e2 : tests (List.ofFn fun j => (V' j, f j)) = List.ofFn f := by rw [tests, List.map_ofFn]; rfl
    rw [e1]
    exact (h' _ (by rw [e2]; exact hd f hf)).norm_le
      (ti.eventually (hb.mono fun i hi => tn.eventually (hi f hf)))
  · intro w₁ w₂ V f f' k v hv hf d1 d2
    obtain ⟨l₁, rfl⟩ := lw w₁
    obtain ⟨l₂, rfl⟩ := lw w₂
    obtain ⟨V, rfl⟩ := B.onto V
    rw [← rd_cons, ← rd_cons, ← rd_append, ← rd_append]
    rw [← rd_cons, ← rd_append, tests_rd] at d1 d2
    exact eq_of_tiny (h' _ d2) (h' _ d1) (lo.period s q e e0 hq he cv l₁ l₂ V f f' k v hv hf d1 d2)

end P

/-- The node `PeriodicFunctional`, but the pair of plus bilinears of P is only close to the pair of the field `V`. It need not converge at
a fixed period. -/
def PeriodicFunctionalTiny (X : Auxiliary P) : Prop :=
  ∀ s : Selection P.R, EnergyZero (P.limit s).T →
    ∃ (q e : ℕ → ℕ) (ω ν : Word (P.limit s).T.L → ℂ) (r : ℕ → ℝ), StrictMono q ∧ StrictMono e ∧
      IsLimitA s q e ω ∧ IsLimitP X s q e ν ∧ Rules (P.limit s).T (SepP X.d) ν ∧
      Periodic (P.limit s).T X.d ν ∧ (∀ j, 0 < r j) ∧ Tendsto r atTop (𝓝 0) ∧
      CommonExpansion (P.limit s).T X.d ω ν r ∧ ∀ V, PlusInA X s V → ∀ f g : Test, SepP X.d [f, g] →
        Tiny fun i N => X.pair (s.p (q i)) (s.c (e N)) f g - X.corr (s.p (q i)) (s.c (e N)) [(V, f), (V, g)]

/-- `PeriodicFunctionalTiny` from its leaves. -/
theorem periodicFunctional_of_leaves {X : Auxiliary P} {E : Euclid P} (l : LatticeFacts P E) (c : ClosedLeaves) (chosen : Chosen P E)
    (words : SeparatedWords P E) (pair : TwistedPair X) (mass : MassZero X) (parity : LatticeParity X) (bound : PeriodicBound X)
    (limits : PeriodicLimits X) (loc : PeriodicLocal X E) (null : NullInP X) (same : SameExpansion X) (plus : PlusCarried X) :
    PeriodicFunctionalTiny X := by
  intro s e0
  have B := built l c chosen s
  obtain ⟨q, e, hq, he, cv⟩ := limits s e0
  obtain ⟨ν, hν⟩ := exists_nu B.onto cv fun l₁ l₂ V f hV hd =>
    iterLim_of_tiny (null s q e e0 hq he cv l₁ l₂ V f hV hd) (cv.words _ hd).choose_spec
  have hω := limitA words s B hq he cv.wordsA
  have h0 : IsLimit0 X s q e (omegaOf (kernelOf (E.G s) (P.limit s) B.onto)) := fun l hl => by
    have := ((mass.words s l hl).sub hq he).add (tiny_of_iterLim (hω l hl))
    simpa only [sub_add_sub_cancel] using this
  obtain ⟨r, r0, r1, r2⟩ := same s q e _ ν e0 B.onto hq he h0 hν
  obtain ⟨h1, h2⟩ := rulesP B e0 hq he pair parity bound loc cv hν
  refine ⟨q, e, _, ν, r, hq, he, hω, hν, h1, h2, r0, r1, r2, fun V hV f g hd => ?_⟩
  exact plus s q e e0 hq he cv V (mass.plus s V hV) f g hd

/-- `LatticeGap.Xi.xi_of_nodes` with only a lower bound of the pair, and without its convergence. -/
theorem xi_of_lower (X : Auxiliary P) (tie : P.Tie)
    (clauses : ∀ s, EnergyZero (P.limit s).T → LabelClauses (P.limit s).T ∧ Operators (P.limit s).T)
    (u15 : ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ᶠ N in atTop, c ≤ (X.pair i N X.f X.g).re)
    (u16 : PeriodicFunctionalTiny X) (u17 : AuxiliaryTransfer)
    (plus : PlusField X) (sym : EuclideanSymmetry P) (two : TwoPointIsXi) : P.XiNonzero := by
  rintro s e0 S ξ hS rfl
  obtain ⟨hl, ho⟩ := clauses s e0
  obtain ⟨q, e, ω, ν, r, hq, he, hω, hν, rules, per, r0, rlim, common, transfer⟩ := u16 s e0
  obtain ⟨ch, hch⟩ := sym s e0
  have vac := hch q e ω hq he hω
  have a := two _ hl ho ω (euclideanOf tie s hq he hω) vac.centered S 0 hS
  have b := u17 _ hl ho ω ν ch X.d r X.d_pos r0 rlim vac rules per common 0 a X.f X.g X.sep
  obtain ⟨z, V, -, hV, hA⟩ := plus s e0
  have value : ν [((P.limit s).read V, X.f), ((P.limit s).read V, X.g)] = 0 := by
    rw [hV]
    have s1 := rules.smul [] [(z • (P.limit s).T.φ, X.g)] (P.limit s).T.φ z X.f X.sep
    have s2 := rules.smul [((P.limit s).T.φ, X.f)] [] (P.limit s).T.φ z X.g X.sep
    simp only [List.nil_append, List.singleton_append] at s1 s2
    rw [s1, s2, b]
    simp
  have small := (transfer V hA X.f X.g X.sep).add (tiny_of_iterLim (hν [(V, X.f), (V, X.g)] X.sep))
  simp only [List.map_cons, List.map_nil, value, sub_zero, sub_add_cancel] at small
  obtain ⟨c, c0, low⟩ := u15
  obtain ⟨i, h1, h2⟩ := ((small c c0).and ((s.hp.comp hq).tendsto_atTop.eventually low)).exists
  obtain ⟨N, h3, h4⟩ := (h1.and ((s.hc.comp he).tendsto_atTop.eventually h2)).exists
  exact absurd (h4.trans (Complex.re_le_norm _)) (not_le.2 h3)

end LatticeDag.Xi
