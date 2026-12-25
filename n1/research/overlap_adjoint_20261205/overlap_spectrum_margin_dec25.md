# A positive surplus-eight margin in the full massless vacuum units

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D05.
Li Botao, operator. OpenAI Codex GPT-6 /root, 25 December 2026 UTC.
Use [the fixed tests (1)–(4)](overlap_spectrum_probe_dec25.md)
through **7026c636fce2ea82de9cb6f1042e2773fa8169d5** and
[the relative bound (1)–(5)](overlap_spectrum_sparse_dec25.md),
blob **6accdf271b5c19ab0594d93dd7353f73ce5a14f0**.
We give the lower margin before any continuum extraction.

## 1. Resolving the charge before gauge integration

Let $\mathcal W_N$ denote probe (3). For a gauge history
use the unintegrated ket $v_s^{\rm hist}$ in
[variation §2](overlap_division_variation_dec24.md).
Let $Q$ be the orthogonal projection in its coefficient
basis onto words supported on the sparse sites with
absolute surplus eight. The support condition sets
all unobserved letters to zero. Use $P(A)$ of
[square (1)](overlap_division_square_dec24.md),
blob **d9abbdc1ba3f43b8fa719d4d302433128f12b480**,
with one label for each chirality and color at each
sparse root and rows of $B_s$. Then
$$
 \|Q v_s^{\rm hist}\|=
 \sum_{\substack{A:\ |2\sum_{j\in A\ {\rm lines}}\sigma_j|=8\\
                         \mathrm{complete\ line\ sets}}} P(A).
                                                                    \tag{1}
$$
Indeed the microscopic centered polynomial has only
one value of the surplus by words (5). Every substitution
preserves it since every factor of $B_s$ preserves
chirality. For all other absolute surpluses both
sides of (1) are zero. For absolute surplus eight
apply variation (1) with strength one on the observed
lines and zero on the rest, and take the nonnegative
square root. This argument would not apply directly
to a sum of kets of different ranks.

The conditional law and the complete color sums in
probe §2 count each term of (1) once. In particular
each separate multiplicity pattern is nonnegative
after the physical integral. Use $d\mu$ for the
original gauge law without the fermion Pfaffian
times the normalized auxiliary laws. Write
$d\mu_s^{\rm ref}$ for the unweighted output
probability law of links and tags. At fixed output
let $\mathcal H_s$ be the density obtained from the
individual kets before pairing with the physical
bra. Thus for any measurable set $\mathcal U$ of
output links,
$$
 \mathcal W_N
   =\frac{1}{\mathcal Z}\int\|Qv_s^{\rm hist}\|\,d\mu
   \ge\frac{1}{\mathcal Z}
       \int_{\mathcal U}\|Q\mathcal H_s\|\,d\mu_s^{\rm ref}.         \tag{2}
$$
Use the triangle inequality in the integration at
fixed output as in variation §2. No probability
weighted by the microscopic vacuum Pfaffian occurs
in the numerator.

## 2. One fixed physical scale

Fix $L,K,h$ in the order in probe §2 and sparse §3.
Take the provisional $x$ sufficiently large for the
following estimates as well as the unmarked construction,
before selection of the target. Use the unit torus and
$n_0\le3C_L\lceil(\log x)^2\rceil$ of
[first boxes §1](overlap_division_small_dec24.md),
blob **f96d956f87a57a263ab083e8f49b8460e0f8896c**.
Take $x_j=x+j\ell$, $\ell=11\log L/(3\pi^2)$,
$S_y=\exp((\log\log y)^2)$, $\tau(y)=S_y/\sqrt y$.
Choose $s$ the first level at which
$$
       n=n_0 L^s\ \ge\ 8\,\tau(x_s)^{-1/2},
                     \qquad V=n^4 .
$$
Such a level exists by geometric growth. For large
$x$ it is positive since $n_0\tau(x)^{1/2}\to0$.
Also $K\mid n$ since $j_0$ grows without bound and
$K$ is fixed. The function $\tau$ decreases at large
arguments, since $y(\log S_y)'=2\log\log y/\log y$.
Minimality gives
$$
 n<8L\,\tau(x_s)^{-1/2},\qquad
 Vw(x_s)\le (8L)^4/S_{x_s},\qquad
           \exp(Vw(x_s)/1000)-1\le\tfrac12 .                       \tag{3}
$$
Here $w(x_s)=\tau(x_s)/\sqrt{x_s+\ell}$.
These choices are made once. In particular neither
$s$ nor the physical separation in probe §2 varies
with $N$, and $x$ stays fixed in the continuum limit.

Take on this output lattice the two constant unit
fluxes of [smooth index bridge §§1–3](smooth_index_bridge.md),
blob **c8f58df9632f992f9c1404a3302be2ca14ce7ca6**.
The line bundle of first Chern class
$dx_1\wedge dx_2+dx_3\wedge dx_4$ and its inverse give
an $SU(2)$ bundle. Its complex adjoint has line
degrees $2,0,-2$ relative to that class. The integral
of the square of the class is two, so the absolute
Dirac index is $(2^2+(-2)^2)2/2=8$.
The thermal flat spin line leaves this value unchanged.
Use actual parallel transports in vertex frames.
The fundamental plaquette chords are at most
$2\pi/n^2\le(2\pi/64)\tau(x_s)$. By the cited index
comparison on this one smooth family, for all large
enough $n$ the mass-one Wilson sign has the same
absolute index. The side here tends to infinity
as the provisional $x$ is increased.

Use for $\mathcal U$ the product of open link balls
of chord radius $\rho=\tau(x_s)/32$ around this
field. The chord of any plaquette increases by at
most $4\rho$, so every chord is less than
$\tau(x_s)/2$. All output tests are good, the
output repair is inactive and the caps of sparse
§§1–2 and [bands (6)](overlap_occupied_bands_dec24.md)
hold for large $x$. The link balls are connected
and the Wilson gap persists along their radii.
Consequently for every $U\in\mathcal U$,
$$
     |6V-\operatorname{rank}P_M(U)|=8,\qquad M=L^{N-s}>1 .          \tag{4}
$$
The Haar probability of the product is at least
$(c_1\rho^3)^{4V}$ for an absolute $c_1>0$ by
left invariance and the three-dimensional identity
chart. No fine links have been restricted in (4).

## 3. The integrated density

On $\mathcal U$, [reset (1)](overlap_occupied_reset_dec24.md)
and the empty packing give precisely
$$
 e^{-u_s}\mathcal H_s
    =e^{-S_s(U;\beta_s)-I_s(U)}
           E_H(e^{R_s})\bigwedge(1+C_s)\Psi_H .
$$
Here $S_s(U;\beta_s)$ denotes the gauge action
and $I_s$ is the stationary scalar. From first
boxes (1) and the absolute action estimates there,
for $B=C_{L,h}(1+x_s)$ sufficiently large,
$$
 |S_s(U;\beta_s)|+|I_s(U)|\le BV,\qquad
           0<e^{-u_s}\mathcal Z\le e^{BV}.
$$
For the second upper bound pair the compensated
density with the unit plus bra and integrate the
entire probability law. Positivity follows, for
example, from the open neighborhood of the trivial
thermal field at each finite cutoff. The constants
are independent of $N$.

At every such output the bra of sparse (4) belongs
to $\operatorname{ran}Q$ by (4) above. By sparse
(4)–(5), (3) and $\operatorname{rank}H\le12V$,
$$
     e^{-u_s}\|Q\mathcal H_s\|
            \ge \tfrac12 e^{-BV}(c_K/3)^{12V}.
$$
This is a pointwise norm bound, so integrating the
bra orientation is unnecessary. Substitution in (2)
gives
$$
 \boxed{\displaystyle
 0<\tfrac12 (c_1\rho^3)^{4V}e^{-2BV}(c_K/3)^{12V}
       \le\mathcal W_N
       \le K_s .}                                                   \tag{5}
$$
The upper estimate on the selected cutoff sequence
after onset follows by (1) and variation (4) at
this fixed period. The lower bound holds at every
$N>s$ on the real trajectory. It compares the
full separated coefficient to the full vacuum,
including the scalar cost of the flux region and
the small probability of its coarse link balls.
The event is used only on the right of (2).
Its Haar cost depends on the fixed resolution
and volume. In particular (5) gives no uniform
lower bound on expanding tori.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
