# Independent review of the complete identity-reference thermal Gram bounds

26 November 2026 UTC. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/b08_fixed_rate` research agent.
Proof author: coordinating `/root`; the exact alias argument is separately
attributed to `/root/b08_direct_ward`. The reviewer is distinct from both.
This is an internal AI mathematical and scope review, not external human
refereeing or formal proof-assistant certification.

**Verdict: accepted for the complete identity-link thermal reference and
its first two bare-mass derivatives. B08 remains open.**

Reviewed proof SHA-256:
`3f05c0374ab8a8b46cedecb363a84ca8b610840f4da47133adc5e0515b43b6f8`.
Reviewed verifier SHA-256:
`793df7c8b01bd9cb0a8756e2c495927a435ea3b84c1f04cc45b3a2c9bfab65f1`.
Reviewed certificate SHA-256:
`42957a8dad8dd0838236424065143203378dfc42e0472d7b27091fd7aff28e73`.

The reviewed proof is `free_gram/thermal_gram_bounds.md` in this packet.
I read its complete argument and verifier, checked the original forest
normalization against the pinned full Gaussian and lifted-gap identities,
and independently replayed the exact verifier.

## 1. Complete thermal shell count

I derived the shell count directly in the shifted integer cube. At maximum
modulus `k-1/2`, only the temporal coordinate reaches that boundary; it has
two signs and the three spatial coordinates each have `2k-1` choices.
At maximum modulus `k`, a spatial coordinate reaches the boundary; the
temporal coordinate has `2k` choices and the spatial cube contributes
the difference of its two full cubes. Thus the exact counts are

\[
 2(2k-1)^3,\qquad
 2k[(2k+1)^3-(2k-1)^3]=48k^3+4k.
\]

For even period the enlarged cube retains the spatial boundary duplicates;
for odd period it retains both temporal boundary representatives. These
are positive enlargements of the original thermal sum, not changes to its
boundary condition. The final half-integer shell for odd period has the
two stated radial contributions `16K+8` and `16`.

Using `sin x>=2x/pi` on the exact centered domain gives the factor
`16/N^2` in the squared symbol lower bound. I checked the resulting
normalizations `16 N^2` and `64 N` in the inverse-square and inverse-cube
shell sums. The even-period harmonic estimates and the odd-period
identities give exactly

\[
 \frac1{N^4}\sum_p\frac1{\widehat p^2}\le\frac{15}{16},
 \qquad
 \frac1{N^4}\sum_p\frac1{(\widehat p^2)^{3/2}}\le\frac{17}{32}.
\]

The odd inverse-square remainder after replacing the harmonic sum by
`K` is `4(4K-1)(K-1)/3`, and the inverse-cube remainder is at least
`18`. Both have the required sign. The separate `N=1` check is necessary
and correct. Cauchy–Schwarz on normalized counting measure gives the
remaining inverse-first-power constant `sqrt(15)/4`. Every smallest
thermal mode remains in these estimates.

## 2. Signed mass and all 81 aliases

The full Wilson symbol is normal. Expanding its scalar squared modulus
using `sin^2 p=2(1-cos p)-(1-cos p)^2` gives the exact expression in
equation(11), including `m^2` and every cross term. Since
`1+m>=2591/2592`, the symbol bound holds throughout the complete signed
mass interval. No positivity of the negative-mass Hermitian part is
assumed.

The fine period is `3N` and the retained period is `N`. With unitary
Fourier normalization, a forest row with coefficient `1/9` at each of
its 81 fine sites has alias amplitude

\[
 \frac1{81}\prod_{\mu=0}^3(1+2\cos p_\mu)
\]

up to its unit centering phase. Its squared amplitude is exactly
`f(p)/81`, not `f(p)`. The one-direction alias sum is `9`; all four
directions give `sum_aliases f(p)=81` and total squared row weight one.
The block side is odd, so antiperiodicity is preserved by `k=3p`.

The identity `|sin(3x)|<=3|sin x|` gives
`widehat k^2<=9 widehat p^2` on every alias. After grouping the complete
fine sum into all 81 aliases, its normalization is
`1/(81 N^4)`. These factors produce the exact `3^r` in equation(15).
No exceptional alias is removed or absorbed into an unstated zero mode.

## 3. Constructive Gram representation and mass derivatives

For each full Fourier symbol, the modulus of `D_W^{-r}` is the scalar
`||D_W^{-r}|| I` on all four spinor and three color coordinates. Splitting
that scalar into two square roots, and assigning its complete polar
unitary to one Gram-vector family, gives the matrix entries exactly.
The squared norm of either family at any retained row is bounded by

\[
 \frac1{(3N)^4}\sum_p f(p)\|D_W(1,m;p)^{-r}\|.
\]

At a fixed cell the different spin/color vectors are orthogonal and
have equal norms. Therefore multiplication by the original cell-diagonal
unitary charge matrix preserves this particular Gram bound. The proof
was clarified during review to make that property explicit; an arbitrary
dense unitary would not preserve a generic entrywise Gram bound merely
because it is unitary.

The exact Schur identity is

\[
 D_{\rm ref}^{-1}=\frac13(I+QD_W^{-1}Q^\dagger).
\]

Both required fine inverses exist on this identity reference: the thermal
symbol proves the fine Wilson inverse and the original lifted gap proves
the lifted inverse. Thus the identity proves the retained inverse too.
The canonical forest rows do not move with bare mass. Differentiation
therefore gives exactly the coefficients `-1/3` and `2/3` multiplying
`QD_W^{-2}Q^dagger` and `QD_W^{-3}Q^dagger`.

Direct-sum Gram vectors give the additive identity cost `1/3`. Combining
the complete thermal sums and alias factors yields

\[
 \frac13+\sqrt{\frac{2430}{2591}}<\frac43,
 \qquad \frac{7290}{2591}<3,
 \qquad \frac{153}{16}
       \left(\frac{2592}{2591}\right)^{3/2}<10.
\]

I checked each arithmetic factor and all three strict comparisons.
These are Gram constants for complete covariance entries and their
derivatives. They are not uniform operator-norm inverse bounds.

## 4. Flat holonomies and interacting scope

The added domain check is valid. With each temporal link equal to
`exp(-i pi sigma_3/(6N))` on the fine period `3N`, every plaquette is the
identity and the holonomy is `-i sigma_3`. Its full adjoint action is
`diag(-1,-1,1)`. A covariantly constant charged spinor therefore obeys
the original antiperiodic boundary condition. The forest transports it
to one common vector in each cell, so `Q^dagger Q psi=psi` and
`Q psi` is nonzero. Consequently

\[
 D_W(U,m)\psi=m\psi,\quad L\psi=(1+m)\psi,
 \quad D_{\rm out}Q\psi=\frac{3m}{1+m}Q\psi.
\]

The retained matrix really has a kernel at `m=0`. This proves that the
new inverse Gram theorem cannot be enlarged to arbitrary flat holonomies.
The background and its original Berezin polynomial have not been deleted.

Using one fixed identity reference and keeping all other background
dependence in a complete multiplying polynomial is an exact algebraic
choice. Its uniform interacting norm is a separate estimate. Likewise,
an entrywise Gram bound supplies neither spatial summability of massless
lines nor a relative interacting determinant error. The source and scalar
normalizations, all degrees of the multiplying polynomial, the coarse
complement and the fixed-output-coupling trajectory still have to be
controlled in their stated domains. No B08, score or criterion change
follows from this review.

## 5. Verification actually performed

I independently executed, from the author's `free_gram` directory,

```sh
python3 -I -B verify_thermal_gram_bounds.py --check
```

The final reviewed version passed: 16 complete shifted cubes, 513 exact
period budgets, the full Wilson Clifford identity, all 81 aliases and
all three Gram constants. The verifier also checks the actual full
SU(2) adjoint holonomy and the retained kernel eigenvalue. Its finite
checks agree with the analytic argument above; they are not used to
infer an all-period theorem from finite samples. The source bytes and
Git blob identities checked by the executable remain pinned in the
author's registry.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/b08_fixed_rate` research agent.
