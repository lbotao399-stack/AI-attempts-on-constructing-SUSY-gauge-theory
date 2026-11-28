# Full Wilson inverse on the original low-curvature negative endpoint

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
`/root/ward_mass`. Issue 149, task `cliff40-15`, original
Wilson–Majorana B08.3; 28 November 2026, America/Los_Angeles.
Input: `e06af0b4708af246e463acf8083d2d8bc79492e5`, open PR 166.

This is a bounded actual-field theorem. It supplies the negative-mass
inverse that the positive-mass transport argument did not cover.
It does not orient an integrated current or a Pfaffian, prove that the
low-curvature event dominates the negative-mass law, or construct a
tuned mass. No milestone credit is requested.

The original complete Wilson operator, all lattice sites, all three
adjoint colors, all four spinor entries, spatial periods, temporal seam,
and every wrapping link remain. The low-curvature assumption specifies
the domain of the estimate; it does not alter the physical integration.

## 1. Exact bound and its original endpoint

Use the original Wilson matrix from `current_and_ward.md`, with the
unitary covariant shifts \(T_\mu\), including the antiperiodic temporal
seam. The dagger denotes the adjoint for the complete site/color/spinor
inner product. For every original gauge field,

\[
\boxed{D_W(-1)^\dagger D_W(-1)
\ge\left(1-48\max_p\|I-U_p\|\right)I.}                 \tag{1}
\]

The maximum includes all original elementary plaquettes, including
wrapping plaquettes, in the fundamental two-dimensional representation.
The norm is the operator norm. Whenever the following right-hand side
is positive, every complete spinor field satisfies

\[
\boxed{\|D_W(m)\lambda\|
\ge\left[\sqrt{1-48\max_p\|I-U_p\|}-|1+m|\right]
\|\lambda\|.}                                           \tag{2}
\]

For \(-1\le m<0\), a simpler bound is

\[
\|D_W(m)\lambda\|\ge
\left(|m|-48\max_p\|I-U_p\|\right)\|\lambda\|,
\qquad48\max_p\|I-U_p\|<|m|.                            \tag{3}
\]

At the original negative endpoint and the exact roughness threshold
already used by the upstream all-plaquette theorem,

\[
m=-\frac1{2592},\qquad
\max_p\|I-U_p\|\le\frac1{311040},                        \tag{4}
\]

these give the complete bounds

\[
\boxed{\|D_W(-1/2592)\lambda\|\ge\frac1{4320}\|\lambda\|,
\qquad\|D_W(-1/2592)^{-1}\|\le4320.}                     \tag{5}
\]

The exact arithmetic is

\[
\frac1{2592}-\frac{48}{311040}
=\frac1{2592}-\frac1{6480}=\frac1{4320}.                  \tag{6}
\]

This is uniform in the original period, coupling and holonomies under
(4), and retains every intermediate coordinate in the inverse.

## 2. Shift commutators, including the thermal seam

For distinct directions and either sign of either shift, their
commutator is a translated adjoint plaquette difference followed by
a unitary shift. The antiperiodic signs cancel in the closed elementary
loop, including loops crossing the seam. Therefore

\[
\|[T_\mu^{\pm1},T_\nu^{\pm1}]\|
\le2\max_p\|I-U_p\|,\qquad\mu\ne\nu.                    \tag{7}
\]

The coefficient two follows in the full adjoint color inner product
from \(UXU^{-1}-X=(U-I)XU^{-1}+X(U^{-1}-I)\) and the Hilbert–Schmidt
norm of the color matrix \(X\). Inversion, translation and conjugation
preserve the plaquette norm. No flat connection, commuting holonomy
or gauge choice is required.

Each direction term is nonnegative:

\[
I-\frac{T_\mu+T_\mu^\dagger}{2}
=\frac12(I-T_\mu)^\dagger(I-T_\mu)\ge0.                 \tag{8}
\]

Its commutator with the other direction's Hermitian or anti-Hermitian
half-sum, and the commutator of two anti-Hermitian half-sums, each have
norm bounded by (7): their expansions have four coefficients of
magnitude \(1/4\).

## 3. Exact anticommutator identity and the factor 48

Unitarity gives the full identity

\[
\begin{aligned}
&\left\{I-\frac{T_\mu+T_\mu^\dagger}{2},
I-\frac{T_\nu+T_\nu^\dagger}{2}\right\}\\
={}&\frac12(I-T_\mu)^\dagger
\left(I-\frac{T_\nu+T_\nu^\dagger}{2}\right)(I-T_\mu)\\
&+\frac12(I-T_\mu)
\left(I-\frac{T_\nu+T_\nu^\dagger}{2}\right)(I-T_\mu)^\dagger\\
&+\left(I-\frac{T_\nu+T_\nu^\dagger}{2}\right)
-\frac12T_\mu^\dagger
\left(I-\frac{T_\nu+T_\nu^\dagger}{2}\right)T_\mu\\
&-\frac12T_\mu
\left(I-\frac{T_\nu+T_\nu^\dagger}{2}\right)T_\mu^\dagger.
\end{aligned}                                                \tag{9}
\]

The first two terms are nonnegative. Each difference between the
remaining Hermitian term and one of its unitary conjugates has norm
at most \(2\max_p\|I-U_p\|\), by (7). Their half-sum proves

\[
\left\{I-\frac{T_\mu+T_\mu^\dagger}{2},
I-\frac{T_\nu+T_\nu^\dagger}{2}\right\}
\ge-2\max_p\|I-U_p\|I.                                  \tag{10}
\]

Expanding the complete Wilson square at mass \(-1\), with the
original Clifford relation, gives exactly

\[
\begin{aligned}
D_W(-1)^\dagger D_W(-1)={}&I
+\sum_{\mu<\nu}
\left\{I-\frac{T_\mu+T_\mu^\dagger}{2},
I-\frac{T_\nu+T_\nu^\dagger}{2}\right\}\\
&-\sum_{\mu<\nu}\gamma_\mu\gamma_\nu
\left[\frac{T_\mu-T_\mu^\dagger}{2},
\frac{T_\nu-T_\nu^\dagger}{2}\right]\\
&+\sum_{\mu\ne\nu}\gamma_\nu
\left[I-\frac{T_\mu+T_\mu^\dagger}{2},
\frac{T_\nu-T_\nu^\dagger}{2}\right].
\end{aligned}                                                \tag{11}
\]

The same-direction cancellation is the exact identity

\[
-\left(\frac{T_\mu-T_\mu^\dagger}{2}\right)^2
=2\left(I-\frac{T_\mu+T_\mu^\dagger}{2}\right)
-\left(I-\frac{T_\mu+T_\mu^\dagger}{2}\right)^2.          \tag{12}
\]

There are six anticommutators, six anti-Hermitian-half-sum commutators
and twelve mixed commutators in (11). Each of these 24 terms costs at
most (7); the original Clifford matrices have norm one. This proves
(1), with \(24\times2=48\).

Finally \(D_W(m)=D_W(-1)+(1+m)I\). The reverse triangle inequality
proves (2). For \(0\le x\le1\), \(\sqrt{1-x}\ge1-x\); hence (3).
Normality of the Wilson matrix is not assumed.

## 4. Full negative-endpoint temporal inverse and every mass derivative

Multiply every spinor/color entry at a site by the exponential of
\(h\) times its circular temporal distance from slice zero, where
\(0<h<\log(4321/4320)\). Only the temporal hops change. The two
original spin matrices \(I-\gamma_0\) and \(I+\gamma_0\) have zero
product and sum \(2I\). Squaring the complete changed-hop matrix
therefore bounds its norm by \(e^h-1\). Every spinor entry remains;
no eigenspace is selected. The seam sign has modulus one.

The Neumann inverse estimate around (5) gives, for \(1\le t\le N/2\),

\[
\|D_W(-1/2592)^{-1}(t,0)\|
\le\frac{e^{-ht}}{4321/4320-e^h}.                         \tag{13}
\]

The notation \((t,0)\) means the entire matrix between the original
slice row spaces; all intermediate coordinates remain. Choose exactly

\[
e^h=\frac{4321}{4320}-\frac1{t+4320}.                    \tag{14}
\]

This lies strictly between one and \(4321/4320\). The inequality
\(-\log(1-x)\le x/(1-x)\), \(0\le x<1\), bounds the exponential
loss strictly below \(e\). Thus

\[
\boxed{\|D_W(-1/2592)^{-1}(t,0)\|
\le e(t+4320)\left(\frac{4321}{4320}\right)^{-t}.}         \tag{15}
\]

For every nonnegative integer \(r\), the exact matrix derivative is

\[
\partial_m^rD_W(m)^{-1}=(-1)^r r!D_W(m)^{-r-1}.           \tag{16}
\]

Conjugate this complete power by the same fixed weight (13)–(14).
The weight is not differentiated. This proves

\[
\boxed{\left\|\left.
\partial_m^rD_W(m)^{-1}(t,0)\right|_{m=-1/2592}\right\|
\le r!e(t+4320)^{r+1}
\left(\frac{4321}{4320}\right)^{-t}.}                     \tag{17}
\]

At zero distance the bound is \(r!4320^{r+1}\). For a source row
supported at several times use its minimum circular distance and
one common weight before optimizing. Every term of a centered
time difference remains.

### The complete cubic Ward defect and every conditional mass response

The original \(b_i(U)\), \(i=1,2\), is the conditional Berezin
readout of \(B_0\) against the original full \(\chi\) probe. Here
conditional means the exact complete fermionic integral at the
specified original gauge field, divided by its nonzero oriented
Pfaffian. It is not the fully gauge-integrated readout.

The original \(B_0\) contains every term of the current identity:
the product, Bianchi and gauge-force defects, the Wilson term,
and the point-split cubic gauge-variation term. Its four linear
row bounds, already derived in the pinned upstream transport
proof, are \(192,24,72,96\), totaling \(384\). The full probe row
has norm at most \(12\); its full spinor trace costs four. Each
of the twelve direction/color cubic terms has the original
coefficient \(g^2/4\), the full link derivative nuclear norm at
most \(16\), and three Wick pairings. Thus the exact two
prefactors are

\[
4\cdot12\cdot384=18432,
\qquad
\frac14\cdot12\cdot3\cdot4\cdot12\cdot16=6912.
\]

Every cubic pairing contains one full inverse joining the odd
current cluster at times \(t-1,t,t+1\) to the original probe at
zero. Equation (15), used with their minimum distance \(t-1\),
bounds that inverse. The other full inverse has norm at most
\(4320\). For the original \(t=N/3\), retaining all sites,
spinors, colors, clovers and pairings, this proves

\[
\boxed{
|b_i(U)|\le
\left(18432+29859840g^2\right)N^3
e(t-1+4320)\left(\frac{4321}{4320}\right)^{1-t}.}
\tag{18}
\]

The factor \(N^3\) bounds the entire timeslice sum in both
the linear and cubic terms. The numerical cubic coefficient is
exactly \(6912\cdot4320=29859840\).

All original \(B_0\) rows and coefficients are independent of
the bare mass. In a term with two inverse factors, distributing
\(r\) mass derivatives gives all \(r+1\) Leibniz terms, and
their factorial coefficient is exactly
\(\binom rj j!(r-j)!=r!\). The short inverse contributes
\((r-j)!4320^{r-j+1}\); the long inverse contributes
\(j!e(t-1+4320)^{j+1}(4321/4320)^{1-t}\) before the
Leibniz coefficient. Since \(4320\le t-1+4320\), their full
sum is bounded by \((r+1)!(t-1+4320)^r\) times the
undifferentiated envelope in (18). The linear terms obey the
same enlarged bound. Consequently

\[
\boxed{
\left|\left.\partial_m^r b_i(m;U)\right|_{m=-1/2592}\right|
\le (r+1)!\left(18432+29859840g^2\right)N^3
e(t-1+4320)^{r+1}
\left(\frac{4321}{4320}\right)^{1-t}.}
\tag{19}
\]

The temporal conjugating weight is fixed while taking each actual
matrix derivative. None of the inequalities is differentiated.
The original conditional Gaussian Wick formula is valid by (5),
regardless of the Pfaffian sign. The full integrated Ward identity
is not imposed at fixed gauge field: no replacement
\(b_i=-s_i-mc_i\) was used. Gauge integration, its signed
normalization derivatives and its complementary rough event
remain separate from (18)–(19).

## 5. Scope and the remaining physical estimate

The actual negative-endpoint complete inverse is now controlled at
the same threshold as the all-plaquette theorem. This is an elementary
Wilson admissibility estimate with explicit thermal constants; no
novelty of the general overlap-fermion method is claimed.

The original negative-mass Pfaffian remains signed. Invertibility does
not choose its sign; different low-curvature components need not be
connected through invertible matrices. A positive-mass probability
estimate cannot be transferred to the negative endpoint by replacing
the bare mass by this singular-value margin.

The upstream rough-current argument also requires the full original
normalized gauge weight. The present theorem supplies only its inverse
input on the low-curvature event. Negative-mass normalization, the
complementary event, integrated numerator orientation and comparison
with the actual current signal remain unproved by this argument.

For an eventual critical mass whose magnitude tends to zero, (3)
requires a shrinking plaquette threshold. The fixed threshold (4)
cannot be used on an unproved critical sequence. No integrated
endpoint sign or original \(N\mathfrak m_N\to0\) limit follows.

## 6. Verification and provenance

The adjacent exact checker builds the full period-three thermal
Wilson fixture, retaining \(3^4\times3\times4=972\) coordinates and
noncommuting rational SU(2) links. It checks the Clifford relations,
shift unitarity and thermal wrap, all six identities (9), the entire
identity (11), endpoint arithmetic and a separate rational smooth
plaquette fixture. No floating-point singular value is used as proof.
The finite checks certify algebra; the written argument establishes
the inequalities and arbitrary-period uniformity.

The source registry pins the current/normalization and upstream
transport inputs. This fixture is not a computation of the physical
\(N=36\) gauge integral. A distinct analytic review remains required.
