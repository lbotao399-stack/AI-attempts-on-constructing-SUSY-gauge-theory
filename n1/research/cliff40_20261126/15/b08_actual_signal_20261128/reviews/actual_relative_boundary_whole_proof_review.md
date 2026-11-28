# Distinct whole-proof review of the complete source-response boundary

Human operator: Li Botao. Reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/scope_454`. Author: `/root/actual_signal_454`.
Task `cliff40-15`, Issue 149, original Wilson–Majorana route, PR 166.
Scientific input: `db0a458c9ade46752a5707064ee9f1e0166d0bdb`, tree
`6da8e88c63de96d5ff8edd83dca3d97cabe8bf13`.

**Decision: accept the actual thermal identity, the two complete
auxiliary response counterexamples and the stated one-step
representation-support result. They supply no actual integrated
physical sign, admissible mass or new completion credit.**

This is an internal AI whole-proof review. The exact accepted files and
immutable sources are pinned in
`actual_relative_boundary_review_receipt.json`. The reviewer checked
the source strip, canonical density and support argument, requested
scope wording, and performed a separate symbolic trace calculation.
The constructions and principal proofs are the author's.

## 1. Full original source strip and actual denominator

The original current mark occupies two transfer steps. Its complete
thermal autocorrelation is the sum of four squared Hilbert–Schmidt
norms, with denominator `N^3 Z_N`. Moving to a four-step strip requires
exactly one ordinary transfer factor on each side of that mark.
Multiplication into the two gaps changes the exponents from `t-4` and
`N-t-4` back to `t-2` and `N-t-2`. Thus the padded norm is exactly the
original positive `c_2`, not a reference scale.

I checked the source support against the literal original defect.
Clover rows occupy three time slices. Their centered translates and
the transported clover differences in the product, Bianchi and force
terms occupy at most five slices. The two original link derivatives
in the cubic insertion differentiate a nearest-neighbor Wilson hop,
so the cubic term also fits in the declared four-step mark. Its full
fermionic degree remains present.

The centered mark

\[
\frac12(T^2T_{\Phi_a}-T_{\Phi_a}T^2)
\]

has the correct order. Substitution into the padded trace gives powers
`N-t-3,t-1` in its first term and, after cyclicity, `N-t-1,t-3` in its
second term. These are precisely the original separations `t+1` and
`t-1`. No continuum derivative or lost thermal image is involved.

Cauchy–Schwarz on the direct sum of the four complete marked columns
therefore proves the displayed actual-signal ratio. The remaining
smallness of its numerator relative to the same actual `c_2` is an
unproved physical estimate. A positive form and a correct denominator
do not by themselves prove the needed endpoint error bound.

## 2. Complete auxiliary transfer response

The auxiliary system has a two-dimensional factor and all 64 states
of six canonical complex modes. All four spinor columns are nonzero
and obey the inherited coherent adjoint. The exact sum of their
fermionic source-square traces is 384, while the partition contains
the full factor 64. This gives exactly the coefficient `6/N^3` in
the normalized source correlation.

At the original example's base point, the relative transfer derivative
has eigenvalues zero and one. The perturbation therefore satisfies
the stated relative positive order with no small-eigenvalue constant.
I independently multiplied the two complete arc derivatives and
subtracted the partition response. The resulting expression equals

\[
-\frac{r^{1-t}(2-r^{2t}-r^{4t})}
{(1-r^2)(2+r^{2t})}
=-\frac{r^{1-t}(1-r^{2t})}{1-r^2}.
\]

The equality is exact algebra; both thermal images are retained before
the cancellation. For every fixed admitted period the quantity tends
to minus infinity as r decreases to zero. A bounded source norm and
the relative order constant alone therefore give no finite relative
source-response bound.

I also checked the added corollary with a source independent of r, u
and N. At `u=r^(t-1)`, every transfer entry is nonnegative. Counting
all paths proves the three stated matrix-entry bounds. Substitution
into the complete two-source trace gives

\[
\operatorname{Tr}_2(T_u^{2t}AT_u^tA)
\le3^N(5r^{2t}+r^{4t})
\le6\cdot3^Nr^{2t}.
\]

The retained path that stays in the first state on one arc and enters
and leaves it on the other supplies the coefficient `u^2 r^2/4`.
All other coefficients are nonnegative. Its derivative gives the
claimed lower bound `r^(t+1)/2`. The full partition response is at
most N by cyclicity and the positive relative form order. Hence

\[
\left.\partial_u\log c_2(t;u)\right|_{u=r^{t-1}}
\ge\frac{r^{1-t}}{12\cdot3^N}-N
\longrightarrow+\infty.
\]

No order comparison of noncommuting powers is used. This strengthened
example excludes a generic repair based merely on fixed source
coefficients or finite auxiliary matrix bandwidth.

These are complete auxiliary thermal systems. They are not original
Wilson gauge configurations, realizations of the full Wilson Gauss
constraint, or counterexamples to a Wilson-specific estimate using
additional source identities. The final manuscript makes that
distinction explicit.

## 3. Positive insertion and negative source functional

The two exact determinants of the insertion and its complement are
`131/65536` and `31875/65536`; their first diagonal entries are
positive. Thus the full insertion lies strictly between zero and the
identity. Direct multiplication gives the manuscript's inserted trace.
At `t>=12`, its positive terms sum to less than `1/64` and its negative
term has magnitude greater than `1/32`, so the trace is less than
`-1/64`.

The uninserted trace is strictly positive and all 128 states and four
spinor outputs multiply numerator and denominator by the same positive
factor. The arbitrary-time insertion functional is consequently not
a positive state. This verifies the stated logical limitation of the
source norm. It does not identify the auxiliary insertion with an
original gauge-event indicator.

## 4. Actual canonical density and infinite representation support

The canonical density polynomial claim is justified by the source
formula. Its spatial pairing matrix is the original hopping pairing
matrix divided by `2 kappa`; it is a finite linear combination of
adjoint spatial shifts, independent of m. Both fermion exterior
exponentials terminate at the complete finite occupation degree.
The factor `det B_m Gamma(B_m^(-1))` consists of complementary minors
of the full spatial matrix. Hence every complete density matrix
coefficient is polynomial in the original link entries and their
inverses; no actual source occupation is removed.

Changing one spatial link to the displayed diagonal complex test
matrix affects exactly four original spatial plaquettes. Each has
fundamental trace `z+z^(-1)`. The full spatial weight is consequently

\[
\exp[-\beta(4-2z-2z^{-1})]
=\exp[2\beta(z+z^{-1}-2)].
\]

The constant canonical vacuum is gauge invariant. Strict positivity
of the complete density on compact links implies that its image is
not the zero vector. At least one of its Laurent-polynomial
coefficients on the test family is nonzero. Multiplication by the
displayed exponential gives essential singularities for positive beta,
which are incompatible with finite gauge representation support.

Each original Wilson convolution coefficient is strictly positive.
The right square-root convolution preserves the constant vacuum up
to a positive scalar, and the left one multiplies every representation
coefficient by a nonzero number. It cannot convert infinite support
into finite support. This proves the stated one-step assertion for
the actual transfer acting on that physical constant section.

The conclusion defeats a general finite-degree propagation argument.
It does not independently prove that every specific propagated current
column has infinite support, and it does not exclude weighted bounds
on the full representation tail. The corrected manuscript retains
both limitations.

## 5. Verification and acceptance

I ran the final command

```sh
python3 -I -B /workspace/scratch/b6160f8cb825/signal454-actual/verify_actual_source_relative_boundary.py --check
```

It passed all four declared groups and 136 internal assertions,
including the complete 128-state fixed-source calculation. The seven
immutable source copies were checked separately. I also checked the
two-dimensional response and insertion expressions symbolically for
all their parameters; that review calculation is recorded in
`relative_boundary_independent_algebra.json`.

Four primary author groups remain four groups. Internal assertions,
source provenance and reviewer replays add no primary scientific
groups. No original N=36 gauge/Majorana integral was evaluated.

B08.3.3, B08.3.4 and B08.3.5 remain open under their complete unchanged
acceptance. In particular, the conditional actual Cauchy inequality
is not an actual small-error theorem. The result does not establish
the prospective admissibility supplier or justify a new credit leaf.

\[
\boxed{\frac{2021}{50}+0=40.42.}
\]
