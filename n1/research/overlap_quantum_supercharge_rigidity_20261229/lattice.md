# What this means for the lattice theory

Status: conditional. No new estimate for the overlap measure is proved here. The purpose is to say exactly what still has to be measured or proved.

**Correction, later the same day.** The first version of this note listed G, N and S below as open for composites. For *separated* fields much of this is already in the repository, under the hypotheses stated in those notes: the charge on fields of every dimension with `q² = 0` and rotations
([symmetry](../overlap_adjoint_20261205/overlap_schedule_symmetry_dec26.md)), the expansion of separated products at every order ([expansion](../overlap_adjoint_20261205/overlap_schedule_expansion_dec27.md)), the charge modulo four
([equivariance](../overlap_adjoint_20261205/overlap_schedule_charge_equivariance_dec27.md)), and the leading term of the charge, which is `d_0`, on all separated fields ([#1098](../overlap_adjoint_20261205/reduced_differential_20261228/README.md)). The table is corrected. [physical.md](physical.md) combines
these results with the formula: through dimension sixteen the physical charge on the associated graded is the complete charge, up to a linear change of basis. None of G, C, N, S is assumed there. They are what a statement about single coefficients needs, which is the subject of this note.

## What is known

[#1437, physical.md](../overlap_bf_quadratic_jets_20261229/physical.md) treats the separated insertions `O`, `J_i`, `G` of the selected original theory, under the inherited hypotheses listed there. It finds that the physical charge acts
on them as `t` times the triangle, with

    t = -g²/(32π²) [1+o(1)],     g² = 4/β_W,                                                               (1)

where `β_W` is the lattice coupling. Both arrows, `O → J` and `J → G`, are matched.

## A gap in reading (1) as a test of the full `Q_1`

On `O, J_i, G` the additional solution `X'` of [Theorem 1](rigidity.md) equals `d_1` exactly for SU(2). Every total derivative of these operators behaves the same way. So the comparison (1) fixes

    α + β = t,

and not `α = t`. Matching both arrows does not help, since `X'` has the same ratio. #1437 does not claim more than the pair sector, so nothing there has to be corrected. But the step from (1) to other operators needs one of these:

* **a second operator.** For `O² = (b·b)²` the image under `X'` is a total derivative, while `d_1 O²` is not proportional to it;
* **separation.** If two letters at separated points have no contact term, up to a change of basis, then [Theorem 4](descent.md) gives `β = 0` and identifies `α` with the residue of the two-point function;
* **the Leibniz rule.** If the charge is a derivation on separated products, as #1437 (7) has on its sector, and the separated product has an expansion with regular part `A⋆B = AB + O(h)` on which this survives, then Theorem 2 gives `β = 0`;
* **the graphs.** At one loop a gauge field must connect the two letters, and `X'` has no such colour factor.

## The reduction

Suppose a sector of renormalized lattice operators has a fixed dictionary to the words in the jets of `b, c` for which the charge `Q^{lat} = Q_0 + Q_1 + …` has properties (G), (C) and (N) of Theorem 1 and one of the conditions that give `β = 0`, up to errors that vanish in the
continuum limit. Then, up to a redefinition of the operators that starts at second order,

    Q^{lat} = d_0 + Σ_{n≥1} t^n d_n                                                                       (2)

with the **same** `t` as in (1), on all operators of the sector, at any number of derivatives and at every loop order. A limit of such charges has the properties exactly, so Theorem 1 applies to the limit of the rescaled coefficients in each fixed degree.

The charge has to be known only on gauge-invariant operators, where `c` appears differentiated. [relative.md](relative.md) proves the classification in that form, so no BRST extension of the lattice charge is part of the assumptions.

This turns the request for `Q_2, Q_3, …` into a different task. There is no higher-loop number to compute. There are four structural statements to prove for the overlap regulator:

| | Statement | Present state |
|---|---|---|
| G | Restored rotations, dimension and ghost number, so that no other terms appear in the limit | separated fields: rotations and left weight hold, dimension only as a filtration, ghost number only modulo four. Terms that lower the dimension by `6s` are not excluded. Products at one point: open |
| C | At first order the charge touches at most two letters. At higher orders any finite bound is enough | true for graphs. No nonperturbative proof |
| N | `Q² = 0` on composites, including contact terms | holds on separated fields. With contact terms it is open, and part of E12.2 |
| S | No contact term between separated letters, or the Leibniz rule for the regular part of the product | the Leibniz rule holds for separated products of gauge-invariant fields and their expansion, with errors that are a power of the cutoff |

## Numbers that a direct test can look for

The higher coefficients are predictions without a free parameter once `t` is known, in the basis where the redefinition is trivial. That is the case when `Q_n` touches at most `n+1` letters, as in perturbation theory. For SU(2), with `D^n` from [action.md](action.md):

    Q_2 (b·b)² = -(5/3)  t² f_{ade} b^a D²(c^d, b^e),
    Q_3 (b·b)² = -(5/54) t³ D³(c·b).

The signs refer to the letters of #1437, where `D_ic = 2λ̄_i` and `t < 0`. For them the structure constants are minus those of the covariant derivative, see [descent.md](descent.md) §3. The product `f_{ade} c^d` does not depend on this choice.

No gauge-invariant operator with two letters sees `Q_2`. `(b·b)²` is the simplest undifferentiated one that does. Its leading obstruction is already visible in the first-order charge, because `Q_1²(b·b)² = -Q_0Q_2(b·b)² ≠ 0`:
a lattice measurement of `Q_1` twice in a row is a two-loop test.

A second kind of number needs no composite operator with more than three letters at one point: the regular part of the product of two separated `O`'s is

    O⋆O = (b·b)² - 2t f_{abc} b^a D¹(b^b, b^c) + …,

see [descent.md](descent.md) (6). It holds in the formal theory. Reading it from a physical correlator also needs the projection of the other letters described below, at first order in `g²`. We have not computed that.

## Operators outside the `b, c` sector

The physical theory has more letters. Their linear tree complex is contractible in the twisted theory, which we take as an input from the literature on the holomorphic twist. The following standard fact then says what a quantum correction can do to them.

*Let `Q = Q_0 + O(h)` with `Q² = 0` on `V[[h]]`, and let `(V,Q_0)` be a direct sum of `(𝒪,d_0)` and a contractible complex `K`, with a chosen contraction. Then `(V[[h]],Q)` is isomorphic to `(𝒪[[h]],Q') ⊕ (K[[h]],Q_0)` by a map that
is the identity at `h = 0`, where `Q'` is given by the perturbation lemma.*

*Proof.* The perturbation lemma gives an inclusion `i'` and a projection `p'` of `(𝒪[[h]],Q')` with `p'i' = 1`, and a contraction of `ker p'`. A contractible complex that is topologically free over `C[[h]]` is determined up to isomorphism by its reduction at `h = 0`. ∎

So on the other letters the quantum correction is a choice of scheme, and only `Q'` has content. Theorem 1 applies to `Q'` if it inherits (G) and (C). That has to be checked for the scheme in use.

## One supercharge at a time

The formula is for the charge `q_-` that defines the twist, on operators built from its letters `b = F_{++}` and `∂_i c ∼ λ̄_i`. The charge `q_+` follows by an undotted rotation and the two conjugate charges by reflection, each on
its own rotated or reflected letters. Two different charges acting on the same operator, and so the full algebra `{q, q̄} ∼ P` with its quantum corrections, are outside this calculation.

## Not claimed

No nonperturbative correction, no value for a coefficient at finite lattice spacing, no operator product of the lattice theory, no estimate for E07.2, E08.2, E10.2 or E12.2, and no change of grade.
