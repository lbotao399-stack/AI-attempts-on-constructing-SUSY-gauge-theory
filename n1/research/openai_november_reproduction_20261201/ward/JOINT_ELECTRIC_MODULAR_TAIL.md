# Diagonal energy-filter removal at the original electric root

Use the original positive, Gauss-projected AP transfer $T$ and its true
signed denominator $Z=\operatorname{Tr}(T^N)$, in the kinetic frame. Let
$H=-N\log(T/\|T\|)$ on its support; x below denotes the physical
energy difference (the entries of `ad_H`), not either absolute energy.
Let $C_e$ be the original link Casimir and $V=1+C_e/\beta$, or
$V=1+(C_e+C_{e'})/\beta$ for two fixed links. These are nonnegative
operator weights, not a change to the transfer or its potential.
Assume both root collar lengths $a,c\ge\delta N$, $a+c=N/2$,
with fixed \(\delta>0\).

## Claim
Let $M$ be an original physical mark, expressed in this frame and at
its actual shifted mark time. One may use any bounded mark with
polynomial operator norm. For a genuine unbounded first-generator leaf
one may instead use $MM^\dagger\preceq Q$, where $Q$ is polynomial in a
fixed sum or a spatial mean of link Casimirs, with polynomial coefficients.
In particular the audited exact CAR bound for a normalized spatial sum
of the constant-coherent electric leaves gives
$Q\le C N^{-3}\sum_e(1+C_e)$ in the kinetic frame. Bounded pieces and
individual kinetic leaves can be reunited by the triangle inequality,
only where written with the original shifted heat factors. No kinetic
generator is moved through a polar isometry.

Assume the established polynomial moments of the *actual* thermal
state $\omega(A)=\operatorname{Tr}(A T^N)/Z$ on the vanishing negative
mass cap, for fixed orders. The one-link result supplies all the
moments below; powers of commuting finite-link sums or spatial means
use convexity. Set $M_R=f_R(\operatorname{ad}_H)M$, for a smooth real
cutoff equal to 1 on $[-R,R]$ and 0 outside $[-R-1,R+1]$, with fixed
transition profile. Then for every $0<\epsilon<\delta/2$ there are
$D,C<\infty$, independent of $R,N$, such that
\[
 \frac{\|V^{1/2}T^a(M-M_R)T^c\|_2}{\sqrt Z}
 \le C N^D e^{-\epsilon R}.
\]
The corresponding unfiltered source norm with this weight is finite
and bounded by $C N^D$. Thus at an interior root the unfiltered
quadratic electric read, including its original scalar contact, can be
replaced by energy-difference bandwidth $K\log N$ with error smaller
than any specified inverse power, by choosing finite $K$ depending on
that power. This is a bandwidth growing in physical units, not a
limiting compact support modification of the source.

## Proof and order of operators
Write $1-f_R=h_++h_-$ on the two tails. For $h_+$ use the identity
\[
 T^a(h_+)_H(M)T^c
 =T^{a-\epsilon N}(e^{-\epsilon x}h_+)_H(M)T^{c+\epsilon N}
\]
on the finite spectral core, and for $h_-$ use the opposite transfer
shift. These identities only redistribute heat in the estimates of the
tail. In each case $g(x)=e^{\mp\epsilon x}h_\pm(x)$ has
$\|\widehat g\|_1\le C_\epsilon e^{-\epsilon R}$: translate by $\pm R$
and apply the fixed exponential profile and its first derivative in
$L^2$, using Fourier Cauchy--Schwarz with $(1+t^2)^{-1}$.
Because the root energy basis may not diagonalize $V$, we never
commute $V^{1/2}$ across any heat factor or spectral compression.

Denote the shifted lengths by $a',c'$, and put $u=a'/2$.
Noncommutative Hölder, in order, gives
\[
 \|V^{1/2}T^{a'} g_H(M)T^{c'}\|_2
 \le \| V^{1/2}T^u\|_{N/u}
      \|T^u g_H(M)\|_{N/u}
      \|T^{c'}\|_{N/c'} .
\]
For $r=N/(2u)\ge1$, the Araki--Lieb--Thirring inequality gives
\[
 \|V^{1/2}T^u\|_{2r}^{2r}
 =\operatorname{Tr}[(T^u V T^u)^r]
 \le\operatorname{Tr}(T^N V^r).
\]
For the middle factor the modular unitaries commute with $T^u$,
so Fourier averaging is bounded on this one-sided weighted Schatten
class. If $MM^\dagger\preceq Q$, min--max for the sandwich and the
same trace inequality yield
\[
 \|T^u g_H(M)\|_{2r}
 \le\|\widehat g\|_1\|T^u M\|_{2r}
 \le\|\widehat g\|_1
      [\operatorname{Tr}(T^N Q^r)]^{1/(2r)}.
\]
For bounded $M$, take $Q=\|M\|^2 I$. The powers of $Z$ on
the three factors add to $1/2$ and $r\le 2/\delta$ is a fixed
number, so a single fixed integer moment above $r$ suffices. For the
unfiltered norm apply the same argument without shifts or multipliers.

Here \(g_H(M)=g(\operatorname{ad}_H)M\). For domains first bound $V$ by monotone spectral truncation. If $M$
is unbounded, use finite transfer spectral compressions $P_jMP_j$.
Their weighted Schatten convergence follows from $T^uM\in S_{2r}$
by ideal norm density and commutation of $P_j$ with $T^u$; the
finiteness of the marked thermal moments places the positive-transfer
eigenvectors in the needed form domains. Taking the source limit
and then the monotone $V$ limit proves the claim. Identity of heat
redistribution need only hold in matrix entries before these limits.

At the native electric root an ordered two-generator insertion,
or the original joined two-electric short kinetic symbol with its
scalar contact, has form bound $C V$ in absolute sesquilinear norm.
Cauchy--Schwarz therefore gives the mixed quadratic comparison:
each tail contributes the product of the weighted tail norm of that
history and the weighted full or filtered norm of the other. This
compares both original histories at the same $Z$; no positive
reference ensemble, modified heat trace, or comparison with an
open-cut norm appears. The bound applies one grouped leaf at a time
and includes fixed finite adjacent shifts that preserve the collar.
It is absolute, not divided by a potentially small current norm.

## Remaining uniform limit
The actual thermal high moments used here are polynomial in $N$,
not uniformly bounded in scaled units. The fixed-$R$ infrared
remainder therefore is not controlled uniformly as $N\to\infty$.
A sufficient true upgrade is a uniform $r$-moment of $V,Q$ in the
actual state for the indicated fixed $r$; no stronger result is
asserted. In particular exponential unweighted heat tails and
first-moment electric vacuum UI alone were not used to identify a
propagated unbounded insertion. Zero collar, full overlapping Ward
words, norm-floor, signed mass slope and score remain open.
