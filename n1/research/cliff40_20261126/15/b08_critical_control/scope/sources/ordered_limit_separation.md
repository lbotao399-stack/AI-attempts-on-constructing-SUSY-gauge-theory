# Explicit separation of the ordered Ward root from the running-coupling test

24 November 2026, America/Los_Angeles. Human operator: Li Botao. Author: ChatGPT,
GPT-6 Astra Pro, mass agent `/root/mass`. Issue 104; canonical input
`510b290145227725715cff8cd36b0842652beb48`.

The complete compact weak-coupling root and the simultaneous channel
bound are results of [PR81, immutable head 43e9be57](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/wilson_compact_ward_root/README.md).
The present contribution makes its channel prefactor, sufficient finite
conditions, and resulting nonuniformity bounds explicit. It does not
prove failure of a correctly shifted interacting critical trajectory.

Use the original Wilson action, all compact SU(2) links, all four gluino
spinor components and three colors, original Pfaffian orientation, and
thermal seam of that source. The full scalar contractions remain the
ones in PR75. Take $3\mid N$, $t=N/3$, and use the full probe
$\chi$; the same upper bounds also hold for its electric and magnetic
probes. No source sector is removed.

## 1. An explicit prefactor in PR81's complete channel bound

Retain exactly the PR81 parameters

\[
u=\frac{g^2}{146279772979200},\qquad
r=\frac1{1016064},\qquad
\eta=N^4e^{-r/u^2},\qquad b=m+u.
\tag{1}
\]

Assume its original hypotheses

\[
0<g\le1,\quad |m|\le1/2592,\quad b>0,\quad
N>2\lceil u^{-1/2}\rceil+2,\quad\eta\le1/4.
\tag{2}
\]

Then every one of the original six normalized amplitudes obeys the
fully numerical estimate

\[
\boxed{
|c_i|,|s_i|,|\tau_i|
\le
\frac{13824(1+\eta N^{3/2})}
 {b(1-\eta)(1-2\eta)}
\exp\!\left[-(N/3-1)\log(1+b/4)\right].}
\tag{3}
\]

Only the unnamed source-dependent constant in PR81(9) is specified
here; its probability and accretivity estimates are imported unchanged.

### Derivation of 13824 with the original rows

For a clover plane, the original convention is

\[
F_{\mu\nu}^a(x)=\frac12
 \sum_{p\in\operatorname{clover}_{\mu\nu}(x)}(u_p)_a.
\tag{4}
\]

Here $(u_p)_a$ is the indicated color component of the vector part of its
unit SU(2) quaternion. This
normalization is also checked by the
[complete physical compiler](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a8af6b60d3882775820939d081c5f858db3c3177/n1/research/team_20261124/c14/canonical_source_metric_20261125/continuation/physical_ward_compiler/proof.md),
equation (4). Each of the four vector parts has norm at most one, so
$\|F_{\mu\nu}(x)\|_2\le2$.

Write $h^\Phi(x)$ for the complete matrix from the twelve original
spin-color coordinates at $x$ to the four spinor coordinates of the
specified field $\Phi(x)$. This is the original full source matrix,
not a change of the field space. The Clifford matrices have operator
norm one, giving the exact upper bounds

\[
\|h^\chi(x)\|\le6\cdot2=12,\quad
\|h^{S_0}(x)\|\le12,\quad
\|h^{T_0}(x)\|\le3\cdot2=6.
\tag{5}
\]

The two trace matrices $C,C\gamma_0$ and the charge inverse are
unitary in the inherited Clifford frame. The electric and magnetic
probes each satisfy the weaker common bound 12 as well.

On the good event $G$ from PR81, the oriented Pfaffian is positive and
the full separated inverse block has norm at most

\[
\frac2b\exp[-d\log(1+b/4)],
\tag{6}
\]

where $d$ is the periodic time distance of its two slices. The event
and its signed integral are spatially translation invariant. Average
the probe over its source slice and divide by $N^3$, as in PR81.
Both full slice source matrices then have norm at most
$12N^{3/2}$. The spinor trace costs four, so the good numerator,
divided by its good positive vacuum integral, is at most

\[
\frac1{N^3}\,4(12N^{3/2})^2\,\frac2b
e^{-d\log(1+b/4)}
=\frac{1152}{b}e^{-d\log(1+b/4)}.
\tag{7}
\]

The bad part is estimated before taking cancellations between
different coordinate minors. For each pair of original Majorana
coordinates, the coefficient of its minor in either trace is an entry
of the full matrix $(h^\Phi)^TM^Th^\chi$, where $M=C$ or
$C\gamma_0$. Each entry has modulus at most $12^2=144$, by
the column norms in (5). The point probe has twelve possible original
coordinates. For each one, the absolute sum over a full sink slice
costs at most $\sqrt{12N^3}$ times the Euclidean norm of that
entire inverse column. Equation (6) bounds this norm; it also applies
after the on-site unitary charge inverse. Since $\sqrt{12}\le4$,
the complete coefficient cost is

\[
144\cdot12\cdot\sqrt{12N^3}\cdot2
\le13824N^{3/2}.
\tag{8}
\]

For every original coordinate minor with nonzero absolute integral,
PR81 gives its bad absolute integral at most
$\eta/(1-\eta)$ times its good absolute integral. A zero absolute
integral contributes zero. Both cases retain all original minors.
The same source uses the signed-normalization estimate
$Z\ge(1-2\eta)Z_{\rm abs}$. Therefore (7)--(8) give

\[
\begin{aligned}
|c_i|,|s_i|,|\tau_i|
&\le\left[
 \frac{1152}{1-2\eta}
 +\frac{13824\eta N^{3/2}}{(1-\eta)(1-2\eta)}
 \right]\frac{e^{-d\log(1+b/4)}}{b}\\
&\le\frac{13824(1+\eta N^{3/2})}
 {b(1-\eta)(1-2\eta)}e^{-d\log(1+b/4)}.
\end{aligned}
\tag{9}
\]

The derivative currents have coefficients $1/2,-1/2$ at the two
neighboring slices. Their absolute coefficients sum to one and their
minimum distance is $N/3-1$. Thus (9) proves (3) without another
factor. Gauge coefficients, every color and spinor coordinate, and
all kernel-saturated contributions on $G^c$ have remained.

## 2. A finite set of sufficient conditions for the simultaneous band

Fix the original $K_0>0$ and a finite $M>0$. Take periods and
couplings satisfying

\[
\begin{gathered}
3\mid N,\quad N\ge300,\qquad
\frac{90\cdot146279772979200\log N}{N}
 \le g^2\le\frac{K_0}{\log N},\\
\log N\ge K_0,\qquad
\log N\ge
 \frac{11\cdot1016064\,K_0^2}
      {2\cdot146279772979200^2},\\
\frac{M}{N^4}\le\frac1{2592},
\qquad M\le\frac9{10}N^3\log N,
\qquad |m|\le\frac M{N^4}.
\end{gathered}
\tag{10}
\]

Every condition in (10) is an explicit inequality. The band is nonempty
when its two displayed endpoints are ordered. For each fixed $K_0,M$,
all of them hold at every sufficiently large compatible period, including
that nonemptiness condition. No numerical period threshold is assumed.

The lower coupling bound gives $u\ge90\log N/N$, and the last
mass condition gives $|m|\le u/100$. Consequently

\[
\frac{99}{100}u\le b\le\frac{101}{100}u,
\qquad b\le\frac{101}{100\cdot146279772979200}<\frac1{100}.
\tag{11}
\]

The upper coupling bound and the second logarithmic bound in (10) give

\[
\begin{aligned}
\eta
&\le\exp\!\left[4\log N
 -\frac{146279772979200^2}
        {1016064\,K_0^2}(\log N)^2\right]
\le N^{-3/2}\le\frac14.
\end{aligned}
\tag{12}
\]

The period hypothesis in (2) also follows. Since $N\ge300$ gives
$\log N\ge1$,

\[
2\lceil u^{-1/2}\rceil+2
\le2\sqrt{N/90}+4
\le N/15+4<N.
\tag{13}
\]

Here $\sqrt{N/90}\le N/30$ holds for $N\ge10$.

The elementary inequality $\log(1+x)\ge x/(1+x)$, for $x\ge0$,
follows by differentiating their difference, whose derivative is
$x/(1+x)^2$. Equations (10)--(11) therefore give the exact exponent
bound

\[
\begin{aligned}
(N/3-1)\log(1+b/4)
&\ge\frac{33N}{100}\,\frac{100b}{401}\\
&\ge\frac{3267Nu}{40100}
\ge\frac{29403}{4010}\log N
>\frac{29}{4}\log N,
\end{aligned}
\tag{14}
\]

because $29403/4010-29/4=661/8020>0$.

## 3. Exact decay of the canonically scaled amplitudes and determinant

From (12),

\[
\frac{1+\eta N^{3/2}}{(1-\eta)(1-2\eta)}
\le\frac{2}{(3/4)(1/2)}=\frac{16}{3}.
\tag{15}
\]

Multiply (3) by $N^5/g^2$, use $b\ge99g^2/(100\cdot 146279772979200)$, and use both (14) and the lower coupling endpoint
in (10). The complete numerical simplification is

\[
\begin{aligned}
\frac{N^5}{g^2}|c_i|,
\frac{N^5}{g^2}|s_i|,
\frac{N^5}{g^2}|\tau_i|
&\le
\frac{16}{3}\,13824\,
\frac{100\cdot146279772979200}{99}
\frac{N^5}{g^4}\,N^{-29/4}\\
&\le
\frac{8192}{891\cdot146279772979200}
\frac{N^{-1/4}}{(\log N)^2}\\
&=\frac{N^{-1/4}}
 {15910068081600(\log N)^2}.
\end{aligned}
\tag{16}
\]

In particular the original canonical scaling of the undifferentiated
channel has the stronger bound

\[
\frac{N^4}{g^2}|c_i|
\le\frac{N^{-5/4}}
 {15910068081600(\log N)^2}.
\tag{17}
\]

Retaining both products in the original determinant gives

\[
\boxed{
\left|\frac{N^9}{g^4}\delta\right|
\le\frac{2N^{-3/2}}
 {15910068081600^2(\log N)^4}.}
\tag{18}
\]

These bounds tend to zero uniformly throughout the entire explicit
band and mass interval (10). They use the signed original measure,
not a replacement Gaussian or an absolute-source measure.

### Comparison with the strictly positive ordered limit

For $m=0$, the full-probe ordered limit in PR81 §2 is strictly positive.
Its notation $w$ satisfies, at $t/N=1/3$ and $z=0$,

\[
w=\frac q2\frac{e^{-2q/3}+e^{-4q/3}}{1-e^{-2q}},
\qquad
-w'=q^2\frac{e^{-2q/3}-e^{-4q/3}}{1-e^{-2q}},
\qquad q=|x|,\quad x\in2\pi\mathbb Z^3\setminus\{0\}.
\tag{19}
\]

The prime in (19) is the derivative in the original scaled time,
as in PR81, not a mass derivative. Its complete sums give

\[
\lim_{N\to\infty}\lim_{g\downarrow0}
 \frac{N^9\delta_N(0,g)}{g^4}
=24\left(18+48\sum_xw\right)\sum_x(-w').
\tag{20}
\]

All summands are positive. Keeping their full sums in (20), and using
only the six terms with $q=2\pi$ to obtain a lower bound, gives

\[
24\left(18+48\sum_xw\right)\sum_x(-w')
\ge
10368\pi^2\,
\frac{e^{-4\pi/3}-e^{-8\pi/3}}{1-e^{-4\pi}}>0.
\tag{21}
\]

This inequality does not alter the momentum sum or the field content.
Equations (18) and (21) are incompatible with a uniform positive lower
bound obtained by carrying the ordered near-zero-mass determinant
estimate into the prescribed simultaneous coupling.

More explicitly, at a fixed period let
$\lim_{g\downarrow0}N^9\delta_N(0,g)/g^4$ denote its actual finite
limit, given by the finite sums in PR81(4). Whenever it is positive and

\[
\frac{2N^{-3/2}}
 {15910068081600^2(\log N)^4}
<\frac12\lim_{g\downarrow0}\frac{N^9\delta_N(0,g)}{g^4},
\tag{22}
\]

continuity gives a strictly positive squared coupling at most

\[
\frac{90\cdot146279772979200\log N}{N}
\tag{23}
\]

where the scaled determinant equals half that fixed-period limit.
Positivity of the complete thermal partition for $m=0$ ensures the
normalized integral is continuous for positive coupling. PR81 supplies
its finite weak-coupling limit. No monotonicity in coupling is assumed.
Equations (20)--(21) ensure (22) at every sufficiently large compatible
period satisfying (10).

The prescribed squared coupling $K_0/\log N$ divided by (23) is

\[
\frac{K_0N}
 {90\cdot146279772979200(\log N)^2},
\tag{24}
\]

which tends to infinity. The ordered-root theorem therefore provides
no determinant margin uniform up to that coupling at the same
near-zero bare masses. Nothing in (18) bounds the ratio $P/\widehat \delta$: two suppressed quantities can have a finite ratio. These
calculations do not exclude a root after the additive mass shift.

## 4. An explicit necessary mass window for a visible physical channel

There is also a form without an unspecified window constant. Suppose
one covered normalized separated channel has modulus at least
$aN^{-p}$, where $a>0$ and $p\ge0$. Assume $N\ge12$,
$\eta\le N^{-3/2}$, $b\le1$, and the remaining hypotheses of (2)
whenever $b>0$. If $b\le1/N$, its mass
already obeys $m\le-u+1/N$. Otherwise (3), (15),
$N/3-1\ge N/4$, and $\log(1+b/4)\ge b/5$ give

\[
aN^{-p}\le73728N\,e^{-Nb/20}.
\tag{25}
\]

Taking logarithms and retaining both cases proves

\[
\boxed{
m\le-\frac{g^2}{146279772979200}
 +\max\left\{\frac1N,
 \frac{20}{N}\left[(p+1)\log N+\log\frac{73728}{a}\right]
 \right\}.}
\tag{26}
\]

If $b\le0$, (26) holds directly as well; use of (3) is unnecessary
in that case. For $g_N^2=K_0/\log N$, its explicitly stated finite
hypotheses other than the sign of $b$ hold eventually in the original
mass interval. Formula (26)
is necessary for the stated channel visibility; it is not a root
existence or determinant lower-bound theorem.

The [exact algebra certificate](terminal_ward_algebra_certificate.json)
checks all rational constants in (7)--(18), (21), and (25). The
probability, compact-residue and inverse-block theorems retain their
immutable PR81 provenance and are not inferred from this finite check.
