# Independent review of complete relative Gaussian response and its conditional specialization

26 November 2026 UTC. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/b08_fixed_rate` research agent.
Proof author: `/root/b08_direct_ward`; the thermal Gram theorem and replica
observation are separately attributed to the coordinating `/root` agent.
The reviewer is distinct from these authors. This is an internal AI
mathematical and scope review, not external human refereeing or formal
proof-assistant certification.

**Verdict: accepted at the stated reference-response and finite-volume
conditional canonical-source scopes. B08 remains open.**

The final reviewed versions and exact replay are recorded in
`relative_gaussian_review_receipt.json`. The proof is
`relative/relative_gaussian_ward_response.md` in this packet. I read its
complete argument, the actual PR173 source/domain statement, the original
Ward condition and coupled response, and the separate all-period Gram
proof. My independent review of that Gram proof is recorded separately.

## 1. Complete Gaussian map and affine-marker constants

The normalized moment of an ordered retained monomial of degree `2k` is
the full covariance Pfaffian for that insertion. The complete covariance
Gram constant is less than `4/3`; its first two bare-mass derivative
constants are less than `3` and `10`. Gram's determinant inequality and
`Pf(A)^2=det(A)` give the moment bound `(4/3)^k`. The original retained
coefficient radius two assigns weight `4^k`, so the normalized moment
functional has operator norm at most one. This is a complete-coefficient
estimate, with every field in the Gaussian and every source contact kept.

The affine covariance plus `s` times its first derivative has a Gram
representation of constant at most `4/3+3|s|`, obtained by orthogonal
direct sums with the complex phase on one vector family. On
`|s|<=8/9` this is at most four, so its full moment map is contractive at
radius two. The auxiliary marker describes a terminating Pfaffian
polynomial; it does not require an invertible covariance at every marker
value and is not a physical complex-mass disk. Cauchy's formula gives

\[
 \|\partial_m\mathcal G_m\|\le\frac98.
\]

For the covariance second derivative, the affine radius is
`(4-4/3)/10=4/15`, giving `15/4`. For two first derivatives the second
Cauchy coefficient contributes `2(9/8)^2`. The full chain rule therefore
gives exactly

\[
 \|\partial_m^2\mathcal G_m\|
 \le\frac{15}{4}+2\left(\frac98\right)^2
 =\frac{201}{32}.
\]

No inverse of a selected minor is used. In particular the proof remains
valid when an insertion moment vanishes.

The same conclusion applies to any finite number of independent copies.
The covariance and its derivatives are block diagonal, and each row lies
in one orthogonal copy. Their row Gram constants remain `4/3`, `3`, and
`10`; they are not multiplied by the number of copies. Applying the same
affine-marker argument to the whole block matrix proves the stated
replica-independent derivative constants. All complete fields and source
labels in every copy remain.

## 2. Scalar normalization and moving-reference contacts

The exact blocked density is factored as its original positive body,
the complete identity-reference Gaussian, and a complete multiplying
polynomial. Consequently its full saturation is exactly

\[
 \mathcal Z=H_{\rm lift}Z_{\rm ref}\,\mathcal G_m(P),
 \qquad
 Z_{\rm ref}=3^{-6V_c}
   \frac{\operatorname{Pf}(C_cD_{\rm ref})}{\operatorname{Pf}C_c}.
\]

The reference Pfaffian is divided out algebraically in the normalized
map. Its possible small size with volume has not been replaced by a
pointwise lower estimate. The body and physical partition functions are
kept distinct.

I differentiated the factorization. Its derivative contains both the
positive quadratic term `chi^T C_c D_ref,m chi/2` and the complete
body-normalization subtraction. The residual formula for `log P` has
`R_m` minus the derivative of the moving reference quadratic. Its sign is
correct, and the proof does not assume that these two terms cancel.
The first and second product rules retain the derivatives of the full
polynomial and all source/contact terms. At the canonical identity
reference the covariance is independent of the bare coupling, so its
coupling derivatives stay entirely in that polynomial.

## 3. Original determinant readout and relative marked comparison

The original four-component sink/probe tags remain distinct. A unitary
charge contraction has entries of modulus at most one, so its full pair
readout has norm at most `rho^(-2)` in the complete coefficient norm.
The sign from placing both odd source tags on the left is correctly
included.

In the symmetric two-copy determinant readout, the two source-type
orientations have disjoint label supports. Within either orientation,
the coefficient is one half of a difference of two products of unitary
entries; its modulus is at most one. The full determinant readout
therefore has norm at most `rho^(-4)`, without summing that bound once
more over the two disjoint orientations.

The tensor identity

\[
 P\otimes P-P_0\otimes P_0
 =(P-P_0)\otimes P+P_0\otimes(P-P_0)
\]

gives the stated determinant error `rho^(-4)(A+A_0)e`. Its first marked
derivative uses the complete two-copy Gaussian price `9/8`, followed by
the exact derivative of this tensor identity. This gives precisely the
three terms in equation(23). These are conditional comparison estimates:
the complete factor errors and marked errors still have to be established
at the signal scale of the original determinant.

The proof distinguishes PR75's fixed-bare prescription RC from its
fixed-output variant RC'. The latter uses the actual ratio
`partial_m beta_0/partial_beta beta_0`; its existence and nonzero
denominator are not supplied by the reference theorem. Its second
directional derivative includes the derivative of that ratio, with the
minus sign in equation(25). All mixed beta/mass polynomial marks remain.

The common scalar `H_lift Z_ref` multiplies all six currents. It cancels
from their degree-two determinant quotient and from the degree-four
derivative Wronskian, including its own derivatives. Thus the comparison
does not add a separate quantitative physical partition lower-bound
prerequisite. The original current determinant remains the required
nonzero denominator.

## 4. Actual finite-volume conditional canonical-source theorem

Section7 uses the actual PR173 first law at the identity coarse center,
with its already admitted canonical source map, its complete source
radii, and its joint mass/coarse domain. Its reference Gaussian is frozen
at the real mass center. The global complete logarithm bound is
`b V_c/2`, and the displayed extra condition is `b V_c/2<log 2`.

Contractivity gives the full coefficient error
`epsilon=exp(b V_c/2)-1<1`. At the real center the source-empty
normalized coefficient is real, and the reference Pfaffian has the
positive orientation continued across the nonsingular real interval.
Thus the actual conditional partition has the stated positive relative
floor `2-exp(b V_c/2)`.

The stronger normalization estimate is valid in the whole joint
commuting-mark coefficient algebra. If `u` is the norm spent on the
source-empty error, the remaining source coefficients have norm at most
`epsilon-u`. The inverse source-empty factor has norm at most `1/(1-u)`.
Therefore

\[
 \frac{\epsilon-u}{1-u}\le\epsilon,
 \qquad 0\le u\le\epsilon<1.
\]

The source-empty and nonempty coefficients are disjoint parts of the
same absolute coefficient sum. Treating them as independent error
budgets would lose this strengthening. Every normalized nonempty-source
degree is included. The stated factorial and inverse-radius prices for
all mass/coarse center derivatives follow directly from the complete
Taylor norm.

Two scope clarifications requested during this review are incorporated.
First, the actual specialization covers the already admitted PR173
source family. The sixteen curvature-dependent Ward tags require their
full source-map/rooted prices to fit that same domain; absolute Ruelle
moments alone do not prove the needed connected admission. Second,
choosing the exponent `b` with volume changes the admitted coupling and
radii. The finite-volume inequality therefore does not by itself admit
the original logarithmic-coupling trajectory. The complete coarse Haar
integral and its nonadmitted complement are not estimated by this
conditional theorem.

## 5. Reference domain and remaining physical obligation

The identity reference cannot be replaced by every flat holonomy; the
separate Gram proof gives a complete flat background where the retained
matrix has eigenvalue `3m/(1+m)` and a kernel at zero mass. All such
background dependence stays in the complete multiplying polynomial.

The real jet bounds are also correctly distinguished from a common
complex physical-mass disk. At fine momentum `(pi/N,0,0,0)`, the free
Wilson inverse has the stated poles

\[
 m=\cos(\pi/N)-1\ \mathord\pm i\sin(\pi/N),\qquad
 |m|=2\sin(\pi/(2N)).
\]

The forest form factor at this momentum is nonzero. For the original
periods `N>=6`, no other alias in its retained momentum block shares
this pole, so its full spinor residue cannot cancel. These poles
approach zero with period. The affine-marker proof and the frozen-real
reference specialization avoid making a false uniform complex-mass
claim.

The work supplies a complete reference response operator and a bounded
actual conditional-source result. It does not establish the relative
interacting factor/marked errors, the original determinant margin, its
required slope, or a growing admitted critical trajectory. No score,
criterion, source normalization or physical prescription is changed.

## 6. Exact verification

I independently executed the final isolated author command from the
`relative` directory:

```sh
python3 -I -B verify_relative_gaussian_response.py --check
```

It passed 28,892 exact checks and nine immutable or same-packet source
identities. I also read the complete verifier. Its fine-period-three
fixture checks the full 81-alias reference algebra and all twelve
retained spin/color coordinates; that fixture is explicitly outside
the original B08 period prescription and is not promoted to a physical
trajectory. The complete source-polynomial and two-copy charge-pair
factorizations, affine Pfaffian chain rule, full spinor determinant
readout, moving-direction derivative and joint normalization budget
are checked with exact arithmetic. The source/contact determinant
fixture is explicitly synthetic, not the interacting Wilson currents.

The final proof/verifier/certificate hashes are recorded in
`relative_gaussian_review_receipt.json`. The review accepts only the
finite algebra actually executed by that replay.
Uniformity in volume rests on the Gram and affine-marker arguments
above; the actual conditional statement rests on the cited PR173
domain together with its displayed finite-volume inequality. Neither
is inferred from a finite lattice fixture.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/b08_fixed_rate` research agent.
