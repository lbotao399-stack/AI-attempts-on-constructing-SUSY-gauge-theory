import LatticeDag.Xi

/-!
# One statement on the small torus for `NullInP` and `PeriodicDerivative`

In the notes a field is a tuple of polynomials with derivatives of the test function: `O(V; g) = Σ O(v_{w,γ}; ∂^γ g)`.
Here such a tuple is a finite list of pairs (label, directions).
-/

open GoT LatticeGap LatticeGap.Xi LatticeDag LatticeDag.Xi Filter

namespace Recon

/-- `∂_γ f` for a list `γ` of directions. The empty list gives `f`. -/
noncomputable def dirs (γ : List (Fin 4)) (f : Test) : Test := γ.foldr partialT f

/-- **A field that vanishes on the large torus vanishes on the small one**, for the fields of the notes, that is with derivatives of the test function. In place of `Xi.NullInP` and `Split.PeriodicDerivative`.
A field is a tuple of labels `V_j` with directions `γ_j`: `O(g) = Σ_j O(V_j; ∂_{γ_j} g)`. If on A, at mass zero, it tends to zero beside all separated words and for all `g`, then on P it tends to zero
beside all separated words, the empty word included. Both sides subtract the mean value on A at mass zero (`field0`, `Auxiliary.field`). `Tiny` speaks of large periods of A only; the period of P is fixed.
As `NullInP`, this is asked for the one renormalization `X.R0`, so it is also a condition on its choice [#1905].
`NullInP` is the case of one label without derivative (`Recon.nullInP_of`), `PeriodicDerivative` the case `O(∂_μ V; g) + O(V; ∂_μ g)` (`Recon.periodicDerivative_of`). The converse holds too (`Recon.nullOnP_of`).
All three theorems use `LatticeFacts`, `ClosedLeaves`, `Chosen`, `SeparatedWords`, `MassZero`, which the root has. So this asks nothing more than the two together. A proof must use neither of the two.
Sources, all on paper and conditional on the notes they cite. For ordered fields: [MG gap_periodic_functional_dec27.md, §1, l.63-65: "The profile `f` is smooth in a small chart and may be differentiated
according to the components of `V`."; assertion 2, l.80-82: "In P, beside separated local words including the empty word, each such field factors through the **A** quotient `𝒬_w̄ = 𝒱_w̄/𝒩_w̄` of Symmetry.";
its proof: §4, (7) and l.409-412; wide supports: l.311-317]. The words here are of ordinary polynomials: [small_torus_contacts_20261230 (#1910), Theorem 2, l.71-78, and l.99: "Split `V` by parity. Each part is
a null vector in the sense of Symmetry §1, for its largest dimension. Functional §4 shows that its ordered field vanishes in P with the scalar of A. Then use (5)."]. The tuples and `𝒩_w̄`:
[OA overlap_schedule_symmetry_dec26.md, §1, l.60: "`O(V;g) = Σ O(v_{w,γ}; ∂^γ g)`", l.63-64: "the space of all `V` with `ω(Ō(V;g)W) = 0` for all `g` and all words `W` away from `supp g`"] -/
def NullOnP {P : Programme} (X : Auxiliary P) : Prop :=
  ∀ (s : Selection P.R) (q e : ℕ → ℕ), EnergyZero (P.limit s).T → StrictMono q → StrictMono e → Converges X s q e →
    ∀ d : List (Label × List (Fin 4)),
      (∀ (l l' : Word Label) (g : Test), SepA (tests l ++ g :: tests l') →
        Tiny fun i N => (d.map fun p => corr0 X (s.p (q i)) (s.c (e N)) (l ++ (p.1, dirs p.2 g) :: l')).sum) →
      ∀ (l₁ l₂ : Word Label) (f : Test), SepP X.d (tests l₁ ++ f :: tests l₂) →
        Tiny fun i N => (d.map fun p => X.corr (s.p (q i)) (s.c (e N)) (l₁ ++ (p.1, dirs p.2 f) :: l₂)).sum

end Recon
