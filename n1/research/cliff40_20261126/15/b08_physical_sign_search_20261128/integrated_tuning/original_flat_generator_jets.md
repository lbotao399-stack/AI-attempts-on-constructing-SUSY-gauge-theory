# The first nonzero original-current weighted-Haar derivatives

28 November 2026. Human operator: Li Botao (lbotao399-stack).
Author: ChatGPT, GPT-6 Astra Pro, agent `/root/integrated_tuning`.
Task: Issue149 / cliff40-15, original Wilson–Majorana B08.3 continuation.
Scientific input: `db0a458c9ade46752a5707064ee9f1e0166d0bdb`, PR166.
Bounded output: this directory. No acceptance criterion or score is changed.

**Proved finite result.** At the original flat field, each complete original
current amplitude and its first weighted-Haar-generator derivative vanish.
Its second derivative is exactly a complete six-fermion correlation. The
four original spinor outputs, three adjoint colors, all clover leaves,
thermal signs and the independent gauge histories remain. For the actual
`N=36` lattice, the complete spatially summed fourth derivatives of both
the original two-history numerator and current determinant are nonzero
at each signed cap endpoint `m=±1/2592`. The latter nonvanishing is proved
by exact finite-field arithmetic, not by a real sign comparison.

The exact source formula identifies a concrete polynomial correction in
the earlier weighted-Haar certificate search. No corrected kernel has
been shown positive on every original gauge field. No physical gauge
integral, endpoint sign, tuned mass, or running-family bound is proved.

## 1. Original coefficients and the original gauge generator

Use the complete fields and normalization in
[the original current identity](sources/current_and_ward.md) and
[the original mass condition](sources/original_condition.md).
As in the earlier weighted-Haar certificate, a hat **with a gauge-field
argument** means the entire unnormalized Berezin coefficient before gauge
integration. For example, with the original separation `t=N/3`,

\[
\widehat c_i(U)=\ell_i\!\left(
\sum_{\mathbf x}\int d_C\lambda\,
 e^{-\lambda^TC D_W(U;m)\lambda/2}
 \chi(t,\mathbf x;U)\chi(0;U)^T\right).
\tag{1}
\]

Replacing the left insertion by the original centered difference of
`S_0` or `T_0` gives `\widehat s_i(U)` or `\widehat\tau_i(U)`.
All are finite polynomials in the original compact link coordinates and
the mass; there is no division by a field-dependent Pfaffian in (1).

The prior weighted-Haar generator on one full gauge history is

\[
\mathcal L_{\beta,1}
=\sum_{e,a}\left[
X_{e,a}^2-\frac\beta4(X_{e,a}S_W)X_{e,a}\right],
\qquad \beta=4/g^2.
\tag{2}
\]

On two or four histories, sum (2) over the independent complete
histories. With the exact original gauge density,

\[
\int dU\,e^{-\beta S_W(U)/4}\mathcal L_{\beta,1}H(U)=0.
\tag{3}
\]

Equation (3) is the previously established integration-by-parts
identity. The present calculation concerns the explicit original
current polynomials to which it can be applied.

## 2. Complete clover derivatives and the first two zero orders

Every original clover leaf contains four distinct fundamental links.
For `T_a=-i\sigma_a/2`, `\sum_aT_a^2=-3/4`, and therefore

\[
\sum_{e,a}X_{e,a}^2F_{\mu\nu}(x)=-3F_{\mu\nu}(x).
\tag{4}
\]

This is an identity at every original compact field, for every one of
the six curvature planes. It applies equally to the inverse word and
to all four leaves. It follows that the same link Laplacian acts as
`-3` on each original `\chi`, `S_0` and `T_0` source row, with the
Grassmann variables held fixed.

At the identity field each clover vanishes. At `N≥36`, the probe links
lie in time layers `{-1,0,1}` and the centered sink links lie in
`{N/3-2,…,N/3+2}`. The periodic time distance between these sets exceeds
one. Every same-link derivative can hit at most one of the two clovers.
Consequently, at the identity field,

\[
\widehat c_i=\widehat s_i=\widehat\tau_i=0,
\qquad
X_{e,a}\widehat c_i=X_{e,a}\widehat s_i
=X_{e,a}\widehat\tau_i=0,
\tag{5}
\]

and

\[
\mathcal L_{\beta,1}\widehat c_i
=\mathcal L_{\beta,1}\widehat s_i
=\mathcal L_{\beta,1}\widehat\tau_i=0.
\tag{6}
\]

The cancellation at the next order is local and exact. At a flat field
`X_{e,a}S_W=0`. In the square of (2), the only remaining drift term at a
source whose value and first derivatives vanish is the contraction of
the Hessian of `S_W` with the Hessian of the source coefficient. The
former joins links of one original plaquette. The latter joins one
probe-clover link with one distant sink-clover link. Their supports
are disjoint. Hence

\[
\left.\mathcal L_{\beta,1}^{,2}\widehat c_i\right|_{U=1}
=\left.\left(\sum_{e,a}X_{e,a}^2\right)^2
       \widehat c_i\right|_{U=1},
\tag{7}
\]

and the same equality holds for `\widehat s_i,\widehat\tau_i`.
This statement is valid for every `\beta`; the first possible nonzero
generator coefficient is independent of `\beta`.

## 3. Exact six-fermion expression

Differentiate the complete polynomial (1). Apply (4) to the source
rows before evaluating at the identity. Every term except one
derivative on each curvature source and one derivative of the Berezin
coefficient at each of those links still contains a vanishing clover.
There are exactly eight surviving product-rule placements. Links from
the two sources are distinct, and the Wilson matrix is a sum of
single-link terms, so `X_{f,b}X_{e,a}D_W=0` for each such pair. Thus

\[
\begin{aligned}
\left.\mathcal L_{\beta,1}^{,2}\widehat c_i\right|_{U=1}
={}&2\sum_{\mathbf x}\sum_{e,a;f,b}
\ell_i\!\left[
\int d_C\lambda\,
e^{-\lambda^TC D_W(1;m)\lambda/2}
\left.(X_{e,a}\chi(t,\mathbf x))\right|_{U=1}
\left.(X_{f,b}\chi(0))^T\right|_{U=1}
\right.\\[-2mm]
&\left.\hspace{25mm}\cdot
\bigl[\lambda^TC(X_{e,a}D_W)\lambda\bigr]_{U=1}
\bigl[\lambda^TC(X_{f,b}D_W)\lambda\bigr]_{U=1}
\right].
\end{aligned}
\tag{8}
\]

Replacing the first differentiated `\chi` by the original centered
`S_0` or `T_0` gives the complete corresponding formula for
`\widehat s_i` and `\widehat\tau_i`. The coefficient `2` in (8)
equals the eight product-rule placements times the two action
derivative factors `1/2`. Both action differentiations carry a minus
sign, whose product is positive. Their quadratic Grassmann factors
are even, so their positions in (8) introduce no additional sign.

For each source, the local cubic row entering (8) is exactly

\[
\sum_{e,a}
\left.(X_{e,a}\chi(x))\right|_{U=1}
\bigl[\lambda^TC(X_{e,a}D_W)\lambda\bigr]_{U=1}.
\tag{9}
\]

No equation of motion has been substituted into (9).

For the clover plane `\mu<\nu`, the derivative is the sum of signed
edge incidences in its four original leaves, with coefficient `1/4`.
The four links incident directly to the clover base cancel between
these leaves. The remaining links and coefficients are

| Link direction | Link base | Coefficient of `T_a` |
|---|---|---:|
| `\mu` | `x+\nu`, `x-\mu+\nu` | `-1/4` |
| `\mu` | `x-\nu`, `x-\mu-\nu` | `+1/4` |
| `\nu` | `x+\mu`, `x+\mu-\nu` | `+1/4` |
| `\nu` | `x-\mu`, `x-\mu-\nu` | `-1/4` |

Across all six planes this retains `48` distinct link terms and `33`
sites. The two original endpoint blocks of each differentiated Wilson
link give, with the original antiperiodic continuation,

\[
\bigl[\lambda^TC(X_{(y,\rho),a}D_W)\lambda\bigr]_{U=1}
=-\lambda_y^TC(1-\gamma_\rho)
      \operatorname{ad}(T_a)\lambda_{y+\rho}.
\tag{10}
\]

The negative sign in (10) and the adjoint color matrix combine as
`-ad(T_a)_{bc}=\epsilon_{abc}`. In every monomial of (9), the three
sites and three colors are distinct. Thus (9) is not the coincident
Fierz polynomial from the earlier complete cubic-defect calculation.

The exact full-source coefficient check gives

| Original cubic row in (9) | Monomials in each of the four outputs | Squared coefficient norm in each output |
|---|---:|---:|
| `\chi` | `1872` | `144` |
| `S_0` | `1872` | `144` |
| `T_0` | `720` | `72` |

The entire four-output identity remains

\[
\sum_{e,a}(X_{e,a}S_0)[\lambda^TC(X_{e,a}D_W)\lambda]
+2\sum_{e,a}(X_{e,a}T_0)[\lambda^TC(X_{e,a}D_W)\lambda]
=\gamma_0\sum_{e,a}(X_{e,a}\chi)
       [\lambda^TC(X_{e,a}D_W)\lambda].
\tag{11}
\]

At the identity field the full free covariance is color diagonal.
Every within-row Wick contraction vanishes because it pairs distinct
colors. All six pairings joining all three fermions of one row to all
three fermions of the other row remain. In each such pairing, the
three-pair Grassmann sign and the two complete color epsilons give
exactly `-6`. There is no selected color or spinor output.

## 4. Actual complete `N=36` thermal calculation

At both original cap endpoints, the full identity-field Wilson matrix
is invertible. For every original thermal Fourier label,

\[
D_W(1;m)^\dagger D_W(1;m)
=\left(m+\sum_{\mu=0}^3(1-\cos p_\mu)\right)^2
 +\sum_{\mu=0}^3\sin^2p_\mu,
\quad
p_0=\frac{(2k_0+1)\pi}{36},\quad
p_j=\frac{2k_j\pi}{36}.
\tag{12}
\]

All `36^4=1679616` labels occur. In particular,

\[
D_W(1;m)^\dagger D_W(1;m)
\ge \sin^2(\pi/36)\ge\frac1{324},
\qquad \|D_W(1;m)^{-1}\|\le18.
\tag{13}
\]

The full `12·36^4=20155392` original fermion coordinates are retained.
The five Clifford coefficients used to evaluate (12) represent the
entire four-by-four spinor inverse at every site. The checker verifies
the exact inverse equation in the scalar, all four vector and all six
bivector coefficients at every site: `18475776` exact modular
residual entries, including both signs at the temporal seam.

Use the prime `100000081` and primitive generator `17`. Primality is
checked by integer trial division. The multiplicative-order checks
retain every original thermal Fourier label, and every Fourier
denominator is nonzero. All matrix and transform arithmetic is
integer arithmetic with explicit overflow bounds. Consequently a
nonzero resulting residue proves the corresponding original rational
Gaussian-integer quantity is nonzero. It supplies no ordering on the
original real numbers.

The exact spin table is computed separately over the Gaussian
integers, with every imaginary part checked to vanish. Its `774816`
nonzero scalar terms include all `2304` source-link pairs and all six
three-line Wick pairings per pair. A common spatial translation of
the summation variable, permutation of the three scalar factors, and
all `48` signed spatial coordinate permutations collect these terms
into `5027` products. The appropriate signs of the three vector
coefficients are included. No time shift or spatial sink is omitted.

[The complete exported product table](complete_original_spatial_cubic_product_table.json)
specifies all coefficients, multiplicities and displacements. For
each term, multiply its three complete inverse coefficients, sum over
all `46656` spatial sink sites, and multiply by its integer coefficient
divided by `16`. The four channels are exactly the two original
readouts of `\chi\chi^T` and the two original readouts of
`T_0\chi^T` for the cubic rows (9). The table is independent of the
mass, temporal separation and modulus.

The full calculation evaluates this sum at `t=11,12,13`. The
original centered differences and (11) recover all six second
generator derivatives, including the original `S_0` row.

## 5. Independent histories and exact nonzero residues

Retain the original two-history polynomials

\[
\begin{aligned}
K_P(U,V)&=\widehat s_2(U)\widehat\tau_1(V)
         -\widehat s_1(U)\widehat\tau_2(V),\\
K_\delta(U,V)&=\widehat c_1(U)\widehat\tau_2(V)
         -\widehat c_2(U)\widehat\tau_1(V).
\end{aligned}
\tag{14}
\]

The generators on the independent histories commute. Equations
(5)–(6) imply

\[
\left.\mathcal L_{\beta,2}^{,j}K_P\right|_{U=V=1}
=\left.\mathcal L_{\beta,2}^{,j}K_\delta\right|_{U=V=1}
=0\qquad(0\le j<4).
\tag{15}
\]

At order four, the only surviving allocation applies two generator
factors to each history. Its coefficient is `4!/(2!2!)=6`. Therefore

\[
\left.\mathcal L_{\beta,2}^{,4}K_P\right|_{U=V=1}
=6\left[
(\mathcal L_{\beta,1}^{,2}\widehat s_2)
(\mathcal L_{\beta,1}^{,2}\widehat\tau_1)
-(\mathcal L_{\beta,1}^{,2}\widehat s_1)
(\mathcal L_{\beta,1}^{,2}\widehat\tau_2)
\right]_{U=1}.
\tag{16}
\]

Use the analogous determinant expression for `K_\delta`.
The original flat Pfaffian `w(m;1)` is nonzero by (13). Dividing only
this fixed-field evaluation by its square gives the exact residues

| Original mass | `(\mathcal L_{\beta,2}^4K_P)(1,1)/w(m;1)^2` | `(\mathcal L_{\beta,2}^4K_\delta)(1,1)/w(m;1)^2` |
|---|---:|---:|
| `+1/2592` | `3436138` | `93505977` |
| `-1/2592` | `26467035` | `27566163` |

Every table entry is a residue modulo `100000081`. Every entry is
nonzero. In particular the exact original numerator and determinant
polynomials have nonzero fourth generator derivatives at both
endpoints. Since (8) is independent of `\beta`, this finite result
holds for every `\beta` at this fixed original lattice size.

For the original four-history residual polynomial from the previous
certificate, every factor again has its first two one-history orders
zero. All orders below eight vanish at the four identity fields. The
only possible order-eight allocation is `(2,2,2,2)`, with coefficient

\[
\frac{8!}{(2!)^4}=2520.
\tag{17}
\]

This does not assert that the residual coefficient has a particular
sign, or is nonzero for every prescribed residual tolerance.

## 6. Consequence for the certificate attempt and remaining estimate

The old seed `H` formed from `K_P`, its first generator derivative,
or its second generator derivative leaves
`K_P+\mathcal L_{\beta,2}H` equal to zero at the identity pair.
It cannot satisfy a strictly positive all-field certificate there.
The actual calculation proves that the third generator derivative
is the first of these successive seeds that can change this value:
its next derivative is (16), which is nonzero at both endpoints.

For the four-history residual, a seed involving only generator
orders below seven has the corresponding vanishing obstruction.
These lower bounds concern this explicit sequence of seeds; they are
not lower bounds on every possible polynomial certificate.

To establish the original physical endpoint sign, one still needs a
complete all-field inequality after adding a weighted-Haar divergence,
or another proof of the actual integrated sign. To establish original
B08.3 directly, one needs the full four-history residual inequality
on one fixed positive `K_0` with `g_N^2=K_0/log N`, and the required
quantifiers in `N`. The present computation closes none of these
acceptance leaves. It supplies a nonzero actual-model seed and its
complete computable source formula.

## 7. Executed checks and attribution

The author ran these commands in the primary Python runtime:

```sh
python3 -I -B verify_original_flat_generator_jets.py
python3 -I -B verify_complete_thermal_cubic_covariance.py
python3 -I -B verify_complete_thermal_cubic_covariance.py --negative-mass
python3 -I -B verify_original_spatial_cubic_seed.py
python3 -I -B verify_original_spatial_cubic_seed.py --negative-mass
```

The local algebra check reports five groups and `464` assertions.
The full spatial calculation includes twelve separate all-four-output
Wick-tensor versus closed-trace checks. The integer source table and
the two complete `N=36` certificates are saved next to this note.

The parent independently identified the cancellation of the four
base-incident clover links and the resulting `48` off-base link terms.
The author independently verified every incidence sign, every complete
cubic coefficient and the nonzero full thermal spatial sums. Distinct
AI review independently contracted the original full cubic rows on the
complete `N=3` thermal lattice, using all `972` original coordinates,
all `27` spatial sink sites and all four spinor outputs. Its direct
six-field calculation agreed exactly with all four exported table
channels. The
[independent replay receipt](../acceptance/independent_small_period_cubic_replay.json)
records this algebra verification. The separated-support premise of
(7) is false at `N=3`; the small-regulator check is only a verification
of the exact source and spatial-sum table algebra. No Lean proof or external human
refereeing is claimed. Prior failed drafts and their corrections are
recorded in the author receipt.
