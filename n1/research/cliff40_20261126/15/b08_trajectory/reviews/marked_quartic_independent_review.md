# Independent review: actual compact marked quartic

25 November 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, separately tasked agent
`/root/b08_source_domain`; author: `/root/b08_mass_flow`.
This is an internal AI mathematical review, not external human refereeing
or proof-assistant certification.

## Reviewed frozen bytes

| File | SHA-256 |
|---|---|
| `actual_marked_quartic.md` | `505c46f8bb10c04c9986d312175e14a73f7e5961b243b2b04758cfa35398a92e` |
| `verify_actual_marked_quartic.py` | `2187bcad871b6d4f5b5e1f8d180362171d1051a743d14a20b42f32be6d18fb18` |
| `actual_marked_quartic_certificate.json` | `aef944a7bd9b21d65d75ac88b04208277b08ec1de84bc799e6ac2ec14d85b92a` |

All three files were copied to an isolated review directory. The source
hashes were checked again after the replay and were unchanged. The command

```sh
python3 -I -B verify_actual_marked_quartic.py
```

exited zero. Its complete output SHA-256 is
`aef944a7bd9b21d65d75ac88b04208277b08ec1de84bc799e6ac2ec14d85b92a`,
identical to the frozen certificate bytes. Python was 3.12.14. The separate
receipt is `review_marked_quartic/replay_receipt.json`.

## Mathematical checks

1. **The actual law is preserved.** The source is the first normalized
   compact forest block at PR53 `dd8b8f0bfa02826bef7d94f874f9f5609e1be24b`.
   The proof retains the same Wilson weight, gauge-kernel denominators,
   lifted Pfaffian, all orbit Haar variables, thermal seam and signed
   mass interval. The stronger inverse bound for the different raw
   centered-path average from PR166 is not substituted.

2. **Every deterministic mass mark is paid.** Equation (5) follows from
   the existing rooted product algebra: `root(G^2)<=2 root(G) row(G)`.
   Two average factors cost `243 exp(162a)` and both rooted average
   placements produce the displayed `2 row(G)^2`. The one-average
   term costs `9 exp(81a)`. The full block entry conversions
   `72,144,72` and original endpoint rotations `exp(3s),exp(6s)` agree
   with the exact complete source supplier. The full scalar score is
   `Tr G/2`, with rooted price `6 root(G)`.

3. **The three-point connection is valid.** For even exterior polynomials,
   the centered triple equals each covariance of one observable with
   the product of the other two centered observables. The centered
   product oscillation is at most four times the product of the
   coefficient norms at each relevant coordinate. The replica
   covariance coefficient therefore is `16/3` for each cut. Taking
   the best of the three cuts gives twice the exponential at half
   the original rate on a minimum tree of the three anchors. Including
   all three such trees yields (9). No factorization of the triple
   into pair covariances is used.

4. **The score sum is volume independent.** The full third support is
   summed through the second anchor-tree edge. For each support,
   `|Y| exp((kappa+nu)|Y|)` is paid by
   `exp(a|Y|)/(a-kappa-nu)`. The existing `kappa<=a/16` makes the
   denominator positive. Fixing the external root in one source atom
   leaves exactly two free anchor sums. The three trees and expanded
   support counts give `4000=(32/3)125 times 3`. The physical
   endpoint tree permits intermediate fine vertices and is correctly
   distinguished from the auxiliary three-anchor tree.

5. **The normalized mass derivative is complete.** Equation (15)
   includes both the directly differentiated quadratic and the
   connected centered scalar score. Rooting either source atom
   cancels the score term's factor `1/2`. The direct pair term has
   no such factor and therefore costs twice the original quartic
   covariance coefficient, giving `80/3`. Differentiation occurs
   in original compact variables before whitening, so a
   mass-dependent stationary coordinate is not improperly frozen.

6. **The retained `g^2` bound has its own rate.** The complete compact
   coefficient radius gives a Euclidean Pauli derivative price
   `sqrt(3)/s`; the finite whitening column costs `B_T`. The smooth
   pair covariance has rate `kappa/2`; optimizing its three cuts
   gives rate `kappa/4`. The direct and triple constants are exactly
   `2 times 25 times 3=150` and `4 times 3 times 125 times 3=4500`.
   All retained spin/color and position coefficients remain. The
   norm includes the stated `h^4`; the proof does not identify it
   with the different four-row operator norm.

7. **Original orbit sources do not acquire an unsupported small factor.**
   Equation (18) has no `g^2` assertion. The separate `g^2` claim is
   made at zero original sources, where the observables depend only
   on gauge variables. Independent orbit integrations can already
   produce original-source fourth-degree coefficients at zero gauge
   fluctuation and are explicitly retained.

## Finite replay scope

The exact eight-generator fixture retains all four retained and four
original source variables, all 28 quadratic terms and all eight scalar
states. At each of three rational masses it verifies the complete
normalized derivative identity and all three centered covariance cuts.
The score-omission and source-contact-omission negative controls are
nonzero. The geometric program checks 2916 rational cases and the
displayed constants. These checks support the finite identities they
execute. The volume-independent conclusion follows from the written
atom and tree sums, not from the fixtures.

## Decision

**Accept at the stated first-block scope.** Equations (18) and (23)
provide a complete original-source fourth-degree mass-response bound
and the separate retained `g^2` bound under the already proved actual
compact law. They close the specified connected three-observable
supplier gap of the PR164 audit.

This review does not award B08. The later interacting incoming law,
all-degree summability, repeated next-input membership, fixed-output
Ward endpoints and slope, and signed physical source normalization
remain independent requirements. The lifted positive scalar law is
not the final physical gauge marginal with its retained Pfaffian.
