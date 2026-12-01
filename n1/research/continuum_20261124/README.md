# Positive transfer and gauge-background locality

**24 November 2026.** Two further estimates toward untwisted
four-dimensional pure N=1 SU(2) supersymmetric Yang–Mills, based on main
`a906e910d2fc2071a1dd763c7529450d75d7cdbc`, reconciled with the newer main
`f554a6aee0f0eb2e94b859e9d5c4d917a316ff73`, and the precisely pinned
research inputs named below. The full continuum theory and its physical
supercharge algebra remain unproved.

[Start here: the construction from the beginning, remaining proof
obligations, and completion rubric](construction_status.md).

The updated account includes the newer positive-mass sector comparison,
the explicit near-zero spectral expectations still needed for the
massless chiral pair, and the correction of the compact action's
rotation symmetry. These upstream changes do not alter either new
operator proof in this directory.

## 1. A positive one-step operator for one Wilson Majorana gluino

[Complete proof](all_slab_majorana_transfer.md) ·
[Exact certificate program](verify_all_slabs.py) ·
[Recorded certificate](all_slabs_certificate.json)

The old normalization argument covered power-of-two open time lengths.
An explicit coherent-state calculation now realizes the **same one-Majorana
functional** by a nonnegative selfadjoint one-step gauge/Fock operator,
with one fixed boundary vector for every temporal length.

With `V_s` spatial sites, `N_t` any positive integer, `a_0` the
trivial-character coefficient of the plaquette weight, `Z_1` the
one-slice joint partition function, and `Z_(g,1)` its pure-gauge
counterpart, the exact bound is

\[
Z_{N_t}\ge a_0^{3V_s(N_t-1)}Z_1^{N_t}
\ge a_0^{3V_s(N_t-1)}(Z_{g,1})^{N_t}
       (1-6\kappa)^{6V_sN_t}>0
\quad(0\le\kappa<1/6).
\]

At the endpoint `kappa=1/6`, the first inequality and `Z_1>0`
still prove strict normalization. The operator is obtained by a direct
Majorana calculation; its positivity is not inferred by taking a square
root of a Dirac determinant. The temporal boundaries are open. A
periodic-time or infinite-volume assertion is not part of this theorem.

The free massless hopping parameter `1/8` lies inside this interval.
The interacting critical mass and supersymmetry restoration are still
separate tasks. This Wilson result does not establish positivity for
the different native blocked-gluino action.

One transfer step advances one Euclidean-time slice. The remaining
ultraviolet integration problem changes the physical lattice spacing;
it requires a further set of estimates.

## 2. Gauge-link response of the native high-degree determinant terms

[Complete proof](background_locality.md) ·
[Exact certificate program](verify_background_locality.py) ·
[Recorded certificate](background_locality_certificate.json)

The earlier higher-degree determinant estimate supplies a summable sum
of perturbation loops, but their coefficients depend on the whole gauge
background. The new theorem bounds the sum of their derivatives with
respect to all original gauge links. A tree-length exponential weight
is allowed, uniformly in lattice volume and auxiliary fermion resolution.

The proof includes both the inverse derivative and the derivative of the
local perturbation, including both gauge-dependent averaging maps. The
resulting local density has an exponentially small response to changes
of distant links. The exact scalar series governing the marked loops,
for the dimensionless smallness parameter `t<1` defined in the proof, is

\[
\sum_{r=5}^{\infty}rt^r
 =\frac{t^5(5-4t)}{(1-t)^2}.
\]

The physical-scale statement explicitly requires the same local and
mixed derivative bounds after rescaling. A small operator norm alone
does not establish those hypotheses. A separate logarithmic envelope
corollary sums **rooted local norms** on successive rescaled lattices;
it does not sum the total action over the growing number of cells.

The estimate concerns operator degrees at least five in the gapped
fine-gluino factor. The first four operator degrees, the massless site
Pfaffian and its source sectors, the probability of the required small
perturbation region, and a joint integration through physical scales
remain unresolved.

## Dependencies and review

The native inverse and fifth singular-value bounds are inputs from
[PR #5 at dd40dd2cf16359a2d37e3fa16a2da7d1ccc0a7a8](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/dd40dd2cf16359a2d37e3fa16a2da7d1ccc0a7a8/n1/research/ultraviolet_20261123).
The Wilson reflection conventions and earlier gauge-weight construction
come from [PR #4 at 7dd2f9a1126e1532cb0ecde08b77e271f8076fa1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/7dd2f9a1126e1532cb0ecde08b77e271f8076fa1/n1/research/continuum_20261123).
Both were separate, unmerged contributions when this work began. The
current note reproduces the one-Majorana transfer calculation explicitly.

The [independent review](independent_review.md) records proof checks and
the independent Pfaffian/Fock comparison. The [verification record](verification.md)
distinguishes finite exact calculations from the analytic all-volume
claims. The [manifest](manifest.json) pins the inputs and file hashes.

## Reproduce

From the repository root, with the repository's SymPy dependency:

```sh
python -I -B n1/research/continuum_20261124/verify.py
```

This entry point runs the two primary certificates and the independent
transfer replay, and compares the structured outputs with the committed
certificates. No Monte Carlo or floating-point result is used to establish
either new theorem.
