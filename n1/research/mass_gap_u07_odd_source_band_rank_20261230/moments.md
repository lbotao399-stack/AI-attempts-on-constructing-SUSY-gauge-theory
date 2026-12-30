# The two tagged laws and the centered four-slot sums

Use the scales of [Probes](probes.md). All subpower notation
below includes the indicated choice of plateau constants and
ratios. The period stays fixed. At a prescribed stop $s$ let
$I$ range over the subsets of the complete paired rows of
the genuine $B_{s,N}$. Write $P_m(I)$ for the unscaled signed
complete word and $p_m$ for the positive sea vacuum Pfaffian.
In the notation of [Columns §1](../mass_gap_u08_filtered_exterior_rows_20261229/columns.md)
use the joint measures on draws and old subsets

$$
 d\nu_e=\frac{P_m(I)}{p_m}\,d\pi_m\quad (|I|\ {\rm even}),\qquad
 d\nu_o=\frac{P_m(I)}{x\rho\,p_m}\,d\pi_m\quad (|I|\ {\rm odd}).      \tag{1}
$$

Here $m=a\rho$, $\rho=L^{-\lceil\sqrt{u_*}\rceil}$,
$u_*=\lceil N^\theta\rceil$, and
$d\pi_m=p_m d\mu_{\rm bare}/\mathcal Z_m$ including the whole
history. In particular the microscopic Pfaffian occurs just
once. We never normalize by the total of the odd measure.
The empty term gives $\nu_e(1)\ge1$. Both totals are at most
$x^{o(1)}$ by Columns (1) and the fixed prefix, or by the
degree-zero estimate below. All claims can also be made for
each fixed $I$ with its correct division.

The quantities $S,b,w,D_1$ are exactly those of
[Trace (1)–(5)](trace.md) on these tagged draws. In this file
$b$ in a moment integral denotes the positive four-slot sum.
The terminal stop of Probes will be denoted by $b_0$.
For $\nu=\nu_e$ or $\nu_o$ we prove

$$
 \begin{aligned}
   \int b\,d\nu &\le x^{4\zeta+o(1)},\\
   \left|\operatorname{Re}\int w\,d\nu
      -2\operatorname{Re}\left(\bar\mu\int S\,d\nu\right)
                           +|\mu|^2 \nu(1)\right|
         &\le x^{4\zeta+o(1)},\\
   m\int D_1\,d\nu_e &\le x\rho\,x^{3\zeta+o(1)} .
 \end{aligned}                                                       \tag{2}
$$

The last estimate uses only even old words. For odd words
one needs the product part of the first line.

## 1. Which coefficients survive

Write $\mathcal L,\mathcal L_I,R_I,C,\alpha_I$ for the
functionals of Probes §2–3. Work with real Taylor coefficients
in the mass variable, allowing complex values of the readings.
Each identity is at a finite cutoff. The undivided word at
$z=0$ vanishes whenever its total chiral excess is two modulo
four, including sectors with accidental kernel. Each mass
derivative inserts one more microscopic pair, of excess two
modulo four with either chirality. This is
[Chirality §§1–2](../mass_gap_d01_common_residual_trajectory_20261229/chirality.md)
and [Response §1](../overlap_adjoint_20261205/CriticalHeights/response.md).
The vacuum has zero first derivative. On a list of test
slots with net charge zero, evaluate

$$
 \mathcal Y_I(A)=
 \begin{cases}
     \mathcal L_I(A;0),& |I|\ {\rm even},\\
     x^{-1}\partial_z\mathcal L_I(A;0),& |I|\ {\rm odd}.
 \end{cases}                                                        \tag{3}
$$

In the second case $\mathcal L_I(A;0)=0$. We include the
empty list. Put $\alpha=\mathcal Y_I(\varnothing)$.
For the vacuum, $C_2$ is the undivided two-slot reading in
vacuum units. $C_2$ vanishes on two same-chiral rows and
$\dot C_2$ vanishes on two opposite-chiral rows.
For an opposite pair $a,b$ put
$r_{ab}=(R_I)_{ab}$ for even $I$ and
$r_{ab}=(\dot R_I)_{ab}$ for odd $I$.
Then

$$
             \mathcal Y_I(a,b)=\alpha C_{ab}+r_{ab}.               \tag{4}
$$

The partner coefficient of each term in (4) is its complex
conjugate. Indeed at positive mass it follows by the
same Schur elimination and partner identity as in Trace §1.
The undivided readings are polynomials at each cutoff and
the vacuum divisor has nonzero constant term. Thus conjugacy
passes to the value and the real derivative at zero. For
a zero old coefficient the extension vanishes by the
null-row argument in Conditioning, before any division.

## 2. Centering before taking absolute values

For any four ordered labels of net charge zero, the identity
$\mathcal L_I=\mathcal L R_I$ gives at order zero in $z$

$$
 \mathcal L_I(a,b,c,d)=\alpha_I\mathcal L(a,b,c,d)
     +(R_I)_{abcd}
     +\sum_{\rm partitions}\!\!\pm
          \big(C_{ab}(R_I)_{cd}+(R_I)_{ab} C_{cd}\big),             \tag{5}
$$

where the three partitions are $ab|cd,ac|bd,ad|bc$ with
signs $+,-,+$. The letters on the last line permute as
indicated. For an odd $I$ differentiate (5), including both
product terms. Since $\alpha_I(0)=0$, the first summand
becomes $\alpha\mathcal L(a,b,c,d;0)$ exactly. There is no
term containing the derivative of the full vacuum four-slot
word. In either parity the four-label residual costs at most
$x^{2\zeta+o(1)}$ in absolute sum by Probes (4). The vacuum
four-slot word is its logarithm coefficient plus its three
signed products of pairs.

First use $a,b,c,d=f_i,f_i',g_j,g_j'$. The uncrossed
vacuum product is zero. In the other two vacuum products,
a crossed pair identifies both centers, with bounded
multiplicity. Bound it by the sum norm of $C_2$ and the
second factor by its maximum. Together with $C_4$ the
absolute double sum costs $x^{4\zeta+o(1)}$. A crossed
$R_I$ or $\dot R_I$ with undifferentiated $C_2$ costs at
most $x^{\zeta+o(1)}$ by the same argument. The uncrossed
term of this type vanishes by the same-chiral $C_2$.

The terms **with a dot on the vacuum pair** require a
different estimate. This includes the uncrossed product
of two same-chiral pairs. Keep the two full degree sums
from [Probes (4)](probes.md). For each partition

$$
    \|\dot C_2\|_1\|(R_I)_2\|_1
         \le x^{3\zeta+o(1)} x^{\zeta+o(1)}
         = x^{4\zeta+o(1)} .                                      \tag{6}
$$

Every double sum used here is contained in this product
with bounded multiplicity since the four labeled occurrences
determine both centers, including $i=j$. This is where
the retained factor $a_i$ in the mixed rooted estimate
matters. Simply bounding two extensive degree sums would
not suffice. We have proved the first line of (2) for (3).

Now take $f_i,g_i,f_j',g_j'$ in that order. The crossed
terms and the fourth logarithm coefficient have the same
bounds, as does (6). The uncrossed terms sum to

$$
             \alpha|\mu|^2+2\operatorname{Re}
                      \left(\bar\mu\sum_i r_{f_i g_i}\right).
$$

Write $\tau=\sum_i\mathcal Y_I(f_i,g_i)$. By (4) this is
$2\operatorname{Re}(\bar\mu\tau)-\alpha|\mu|^2$.
Subtract it **before** taking the absolute value. This
proves the second line at (3). In particular the empty
$Y$ and the two-slot $Y$ from a single tagged evaluation
are used with the ordinary vacuum center. The calculation
does not presume mixing or independence of the old subset
and the centers.

For the last line of (2), on an even tag the complete
test $f_i,f_i'$ or $g_i,g_i'$ alone has charge two and
vanishes at zero. Its normalized derivative equals
$\alpha_I\dot C_2+\dot R_{I,2}$ there, since $C_2=0$
on this pair. By Probes (4) their absolute sum over centers
and both chiralities is at most $x^{3\zeta+o(1)}$.
The positive complete readings at $m$ are exactly the
terms of $m D_1$ times the old coefficient, with the
two chirality signs. This accounts for the extra factor
$x\rho$ on returning to $m$.

## 3. Uniform passage to the actual mass

We justify the use of (3) even with $t$ growing. A
fixed-output estimate with a cost exponential in $V_t$
would be inadequate. Use the actual coefficient norm
of [Analytic §§1–3](../mass_gap_d01_vanishing_sea_mass_20261229/analytic.md)
at mass radius $\sqrt\rho$ with the same vacuum numerical
factor removed, as in Response (4). Through every step
down to $b_0$ the total mass-only increment after
extraction is bounded by $P_N\sqrt\rho\,a_i$ with $P_N$
a fixed polynomial on this plateau. This follows from
the linear envelope at the larger radius and the
$16p h_i^2$ remainder there. In particular its product
with the one-step polynomial is eventually below $1/4$.
There is no variation estimate of an uncompensated
extensive vacuum on this disk.

At $t$ insert the same linear test exponent. Carry degrees
zero through four in the tests and keep **all** mass
degrees at that radius. For clarity, if $D_i(j)$ denotes
the absolute rooted sum at positive test degree $j$, the
one-step majorant on $b_0\le i<t$ has the form

$$
 D_i(j)\le P_N\left[D_{i+1}(j)
        +\sum_{\substack{h\ge2,\ j_1+\cdots+j_h=j\\j_\nu>0}}
                      \prod_\nu D_{i+1}(j_\nu)\right].             \tag{7}
$$

The same polynomial can be enlarged for the birth at $t$.
In the ordered join estimate, after fixing $h\le4$
occurrences carrying tests, the $\ell$ other mass-only
occurrences cost at most $\binom{\ell+h}h 4^{-\ell}$
times the polynomial in the displayed arity. This is
summable uniformly, justifying (7) also at the mixed
coincidences in the left action. The linear case uses
the original per-step linear bound with its scalar cost.
The term $D_{i+1}(j)$ includes a test-bearing occurrence
with any number of mass names in that same occurrence.
Coefficients are taken on the original normalized support,
retaining the regular exponent, seeds, forced entries and
their hits. No diagram is evaluated using positivity of a
compensated coefficient.

The birth costs are polynomial by (1). There are only
$O_J(\log x)$ steps down to $b_0$. Induction on $j$ gives
$D_i(j)\le\exp(C_J\log^2(1+N))$: solve the linear recurrence
at each degree, and the forcing uses at most four previously
bounded factors. The sums of newly emitted scalars satisfy
the same bound, since there are at most $V_t$ roots per
step. Their exponential is truncated only in the test
labels, so it costs a fixed number of such factors.
The terminal absolute evaluation is at the **fixed**
$b_0$ with the common unmarked exponential and packing
bounds of Probes §3. The common compensated empty
denominator differs from one by at most $P_N\sqrt\rho$
in absolute series norm by Analytic. Its inverse costs
at most two by the geometric series. These estimates also
bound the full mass series of each normalized linear
reading, summed over its test-label sets, by
$\exp(C'_J\log^2(1+N))$. In particular no $e^{C V_t}$
is paid.

One can strengthen this last estimate on the positive
mass degrees. Apply the same induction in (7), separating
terms with at least one mass name. Either a test-bearing
occurrence already contains a mass or at least one
mass-only increment was selected in the arity sum.
The former uses an incoming positive-degree sum and
the latter brings $P_N\sqrt\rho$ by summing the same
geometric series starting with $\ell=1$. Birth, scalar
exponentiation, terminal products and empty inversion
obey the same alternatives. Thus at the proof radius
the positive-degree part costs at most
$\sqrt\rho\exp(C''_J\log^2(1+N))$. Equivalently use
the very same argument on the larger radius $\rho^{1/4}$
in Analytic and bound the orders two and up directly
by $(\rho/\rho^{1/4})^2$ at $\rho$.

At the actual mass $\rho$ the total of orders at least
two is therefore at most
$\rho^{3/2}\exp(C''_J\log^2(1+N))$. This is rapid even
after division by $x\rho$ on an odd tag. The powers
of $1-m$ on the paired tests change the stated estimates
by rapid errors as well. The same argument pays the
degree-one term if it is discarded on the even side.
Increasing the plateaus pays these errors after multiplication
by any of the fixed polynomial factors in (2).

Finally apply the signed Schur identity on the actual
positive law to the linear readings at $z=\rho$.
A singular old tag has zero complete coefficient and
all divided terms can be omitted there. Equations
[Trace (1)–(2)](trace.md) identify the complete and
interlaced expectations and the two-slot terms. For each
finite cutoff the integrals exist. For example the
conditioned covariance has norm at most $1/m$ and the
rows are bounded, so the required matrix functions are
bounded there. This proves (2) with exactly the divisions
in (1).
