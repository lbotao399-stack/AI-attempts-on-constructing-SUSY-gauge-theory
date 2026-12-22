# A regular mass for the scalar part of the full Wilson Ward insertion

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201, Wilson–Majorana C14 and C18
at B08. Human operator Li Botao. OpenAI Codex GPT-6 /root,
22 December 2026 UTC. Input main **e065cbc10e3d3ad4eb2686bb6edb85a2c504fb5f**.

## 1. The division to be tested

Use [the physical insertion (1)–(9)](wilson_ward_axial_projection_dec22.md)
**37442b0fdbfdf8c700a3236029126e5a7d876c45**, with the full
original signed law, both independent products at $t=N/3$ and
all $3\mid N$, $N\ge36$. Write $V=N^4$, $g^2=1/\log N$,
$\beta=4/g^2$. The mass interval is $|m|\le1/2592$. Keep one
choice of plaquette orientation at every translated root. The
signed vacuum expectation of the trace is independent of the root
by translation, moving a spin seam with its signs. Put
$$
 \begin{aligned}
 b_{r,u}(m)&=\tfrac1{12}\operatorname{Re}
               \langle\operatorname{tr}E_{x,u}\rangle_m,\\
 a_{r,u}(m)&=m+m^2/2+b_{r,u}(m),\\
 X_{r,u}&=\operatorname{diag}_{x} E_{x,u}-b_{r,u}(m)1 .
 \end{aligned}
$$
At every regular mass, meaning $\widehat\delta\ne0$, one has
$$
 \boxed{\frac{NP}{\widehat\delta}
 =\frac{N}{(1+m)\delta}
    \left(a_{r,u}(m)\mathfrak L_t(1)+\mathfrak L_t(X_{r,u})
                               +\mathfrak L_t(V_{r,u})\right).}       \tag{1}
$$
We will make the first term zero at real masses or smaller than
$1/N$ in absolute value at rational masses, **including the entire
prefactor**. A single value of $u$ suffices for all cutoffs. We
also estimate local insertions of the second term. The total on
the left is independent of the splitting parameter $u$.

## 2. The full spin-color matrix

Use the coefficient $\alpha_*=2G_0+4I_W$, the linearized link
angles, and the infinite volume transverse Gaussian of
[axial symbol (1),(4)–(9)](wilson_axial_symbol_dec22.md)
**200a53b163db9e993c73ac87c0075159bfa7f058**. For $E_{x,u}$ of
physical insertion (7), the constant and linear coefficients in
$g$ vanish **entrywise**. Both factors in each product
$(T_\mu^\pm-1)\psi_{x,u}$ squared against the tent and
$H_0\psi_{x,u}$ squared against the tent vanish at identity on
its support, in the lifted seam frame. With the Hilbert–Schmidt
norm on all twelve rows and columns,
$$
 \sup_{0\le u\le1}
   \left\|[g^2]E_{x,u}-\alpha_*1\right\|_{L^2}
                 \le C r^{-1/2} .                                   \tag{2}
$$

Indeed for $u=0$, the two bond variations in each axis are the
stationary $Z_\mu$ of axial symbol (8) and its negative translate,
up to $C/\sqrt r$ in Gaussian $L^4$. The first variation of
$H_0\psi_x$ costs $C/\sqrt r$ in that norm by (7) there with
$j=r^2$ and $|y-x|_\infty<r$. Thus the replacements in the
averaged bond products cost $C/\sqrt r$ in $L^2$ and the subtracted
Dirac product costs $C/r$. The mean of the stationary result is
$\tfrac12\sum_{\mu\ {\rm axes}}\mathbb E Z_\mu^\dagger Z_\mu
=\alpha_*1$ by (9) there. Its centered variance is bounded by
$C r^{-4}(1+\log r)$ by the squared covariance sum in §3 there,
entry by entry before color trace. The first variation of $d_x$ is
a linear curl with bounded fourth moment. It changes only a bounded
number of summands, at $L^2$ cost $Cr^{-4}$ after averaging.
These estimates prove (2).

Use $\mathcal I$ for a signed middle reading of
[measured patch (1)](wilson_measured_patch_dec22.md)
**6755305872e8886ceafda7346dea3184da73bafd** with integer placements
as in [axial selection §2](wilson_axial_selection_dec22.md)
**189cc7b00ae7a2da87fab418acb951b7b4b1b6a7**. This allows the
original three clock times, either arc and both mixed polarizations.
Let $D_1,D_2$ be the corresponding two column norms. Include the
unmarked signed vacuum with $D_1=D_2=1$. Define the site matrix
$B=E_{x,u}/g^2-\alpha_*1$. There are integers
$r_N\to\infty$, $r_N\le N^{1/8}$, such that for
$r_N/2\le r\le r_N$, all masses in the cap and $0\le u\le1$,
$$
 \begin{aligned}
 |b_{r,u}(m)/g^2-\alpha_*|&\le r^{-1/4},\\
 |\mathcal I(\operatorname{tr}B^\dagger B)|
                         &\le r^{-1/2}D_1D_2,\\
 |\mathcal I(\lambda(x)^T J_x B\lambda(x))|
                         &\le r^{-1/4}D_1D_2,\\
 |\mathcal I(\lambda(x)^T J_x\lambda(x))|&\le C D_1D_2 .
 \end{aligned}                                                       \tag{3}
$$

To prove the passage to this law, fix $r$. Each of the two
vanishing factors in a product is a link polynomial in a tree
frame with zero value at identity, so it is a sum of terms
containing one face difference, by the path expansion in axial
selection §2. Divide one difference per factor by $g$. In the
root contractions in (3) all remaining indices are invariant.
This gives fixed polynomials of precisely the measured patch class.
Their leading compact limit uses the same Maxwell field in each
factor, with independent free Wilson contractions of the ordinary
fermions. The vacuum uses [vacuum patch (1)](../joint65_20261211/wilson_patch_limit_dec12.md).
In particular the second limiting coefficient is bounded by $C/r$
by (2). The first and third are bounded by $C/\sqrt r$ by Gaussian
Cauchy–Schwarz and the bounded free coincident contraction. The
fourth has zero free value by the pseudoscalar spin trace. These
arguments apply coefficient by coefficient in the bounded-degree
polynomial in $u$. No Cauchy–Schwarz inequality for a signed history
is used.

For every sufficiently large fixed upper range all of (3) hold
eventually on its upper half with half the displayed factors,
taking $C=2$ in the fourth. The finite test of axial selection §3
applies with $u$ added to the compact parameter space, using
$3/4$ of the displayed factors for certification. Enclose the
squared differences to width $e^{-4N^2}$ and require the two
squared signals above $e^{-N^2}$ for unit lists. Their eventual
lower bound $e^{-CN}$ from [threshold (3)](wilson_current_threshold_dec12.md)
gives strict slack. Use the largest certified upper range with
the stated cap, lift and separation conditions. It may be required
to pass the earlier axial selection tests as well, since each large
fixed candidate passes both eventually. This proves the joint
claim. In particular, writing $(X_{r,u})_{xx}$ for the onsite block,
$$
 \left|\mathcal I\!\left(\lambda(x)^T J_x (X_{r,u})_{xx}
                                 \lambda(x)\right)\right|
                   \le 3 g^2 r^{-1/4}D_1D_2.                       \tag{4}
$$
This is a local estimate at the specified placements.

## 3. A quadratic separation at the actual couplings

By physical insertion (9),
$$
 [u^2]\frac{a_{r,u}(m)}{g^2}
      =-\frac6{12r^4}\operatorname{Re}
          \left\langle\operatorname{tr}d_x^\dagger d_x/g^2
                                                   \right\rangle_m
      =-\frac{6+o(1)}{r^4}.                                        \tag{5}
$$
The error in the numerator is uniform in $m$ and independent of
$r$ for all lifted ranges. Indeed the single spatial face limit
used in (3) gives a linear curl with variance $1/2$ per color.
For the face in axes $\mu,\nu$ the integral of
$(\hat q_\mu^2+\hat q_\nu^2)/\hat q^2$ is $1/2$ by permutation,
in the normalized Brillouin measure of axial symbol. Each real
adjoint cross-product generator has squared norm two. Including
all four spins gives $4\cdot 2\cdot3/2=12$. Thus (5) does not
require positivity of the fixed-field Pfaffian at negative mass.

On every certified range in (3) one also has
$$
  \sup_{m,u} \big|\partial_m(a_{r,u}(m)/g^2)\big|\le C V^3.          \tag{6}
$$
Indeed $Z_N b_{r,u}/g^2$ is a real polynomial on the real mass line
of degree at most $6V$ by the original finite integral. On any
interval in the cap of length $1/V$ the ratio of maximum to
minimum of $Z_N$ is bounded by an absolute constant by
[the thermal pressure (10)](wilson_signed_pressure_dec12.md)
**893f67f7d8ca929e450324d9ac63a467876355fd**,
$0\le(\log Z_N)'\le6V/(1+m)$. By (3) the polynomial there is
bounded by $C\max Z_N$. The Markov inequality for a polynomial
of degree $d$ on length $h$ bounds its derivative by $2d^2/h$
times its supremum. Divide by the positive $Z_N$, differentiate
the denominator and include $(1+m)/g^2$. Intervals of this length
cover the cap for large $N$, proving (6).

## 4. One value of the splitting parameter for every cutoff

Write $Q$ for each of the four nonzero polynomials
$Z_N,P,\widehat\delta,P'\widehat\delta-P\widehat\delta'$ of
[Ward windows (1)–(2)](wilson_ward_windows_dec20.md)
**bbbaba2fed822e000c8d08a82f40391f1cc9a4ad**,
where prime is the additive mass derivative. Their total degree
is at most $54V$. There is one computable $u\in[0,1]$ such that,
for every sufficiently large required $N$, every certified $r$
in (3), and every real zero $m$ of $a_{r,u}$ in the cap,
$$
        |m-z|>N^{-40}\qquad\text{for every complex zero }z
                   \text{ of any of the four } Q.                    \tag{7}
$$
In fact almost every $u$ has the eventual property.

Here is the construction. Approximate the roots as a multiset to
$N^{-40}$, project their approximate real parts to the closed cap
and call the resulting rational points $p$. At each $p$, for
each integral $2\le r\le N^{1/8}$ satisfying the lift condition,
approximate the three coefficients of $a_{r,u}(p)/g^2$ by
rationals to $N^{-40}$ each. Call the resulting quadratic $q$.
If its absolute leading coefficient is at least $N^{-1}$, remove
the following closed subset of $[0,1]$:
$$
                         |q(u)|\le N^{-22}.                          \tag{8}
$$
By (5) and $r^4\le N^{1/2}$ the leading coefficient test always
passes eventually. If a zero in (7) were within $N^{-40}$, then
$|m-p|\le2N^{-40}$. By (6),
$|q(u)|\le 3N^{-40}+2CV^3N^{-40}<N^{-22}$ eventually.
Thus avoiding (8) proves (7).

By factoring $q$ over $\mathbb C$, points in (8) lie within
$N^{-21/2}$ of one of two roots. Hence the removed length at
each $N$ is at most
$$
            54 N^4 N^{1/8}\,4N^{-21/2}
                      =216 N^{-51/8} .                              \tag{9}
$$
The sum over all integers $N\ge36$ is less than $1/2$, and its
tails have an effective bound by integration. Summability also
proves the almost-everywhere statement without independence.

For effectiveness, all coefficients used here have uniform
computable approximations at fixed $N$ by the compact Haar and
finite exterior expansion of axial selection §3. Nonzero leading
coefficients of known degree allow approximation of all roots,
even with multiplicity. For instance enumerate rational complex
centers and radii below $N^{-40}$ for disjoint circles certified
free of boundary zeros, compute winding numbers by polygonal
approximation with a strict lower modulus bound, and stop when
the counts sum to the degree. Such a finite family exists by
separation of the distinct roots. Repeating a center by its count
gives the stated multiset. Sets (8) have algebraic endpoints,
and the measure of their full complement in any rational interval
is computable by finite union and (9). Starting in $[0,1]$ take
nested closed rational intervals of length at most $2^{-k}$,
each strictly inside the previous interval, disjoint from all
removed sets through $N=k+36$ and with certified positive measure
of the full complement. These intervals exist at every step since
the preceding complement has positive measure and the finitely
many endpoints have measure zero. Dovetail interval trials with
the effective tail bounds. Their unique common point is a single
computable $u$ satisfying (7).

## 5. What is small in the original quotient

Use this fixed $u$ and $r=r_N$ in (3). The endpoints
$$
                     m_\pm=(-\alpha_*\pm 3 r^{-1/4})g^2
$$
lie strictly inside the cap eventually and give opposite strict
signs of $a_{r,u}$, with the indicated order. To justify this
last assertion the error $m_\pm^2/(2g^2)$ must also be small
against $r^{-1/4}$. Impose the additional cap
$r_N\le(\log N)^2$ in the finite choice in §2, which still
admits each fixed range eventually. Now the ratio is at most
$C(\log N)^{-1/2}$. The continuous real coefficient therefore
has an interior zero. By (7) **every** such zero is regular and
annuls the full first contribution in (1).

For these zeros, or for any real point within $N^{-40}/4$ of
one, each of
$$
        P/Z_N^2,\quad \widehat\delta/Z_N^2,\quad
        P/\widehat\delta,\quad (P/\widehat\delta)'
$$
is nonzero, with relative variation at most $1/2$ in the complex
additive disk of radius $N^{-46}$. Indeed each polynomial root
costs at most $2N^{-6}$ in the individual factor increment,
including the inverse factors for large $N$. The total number
of factors with repetitions in any ratio is at most $54V$,
so $\exp(108 V N^{-6})-1<1/2$ eventually. In particular for
each such function $Y$ one has
$$
                  |\log |Y||\le C V\beta^{-1/500}                    \tag{10}
$$
at the real center. To see this apply Ward windows (2) on a
real subinterval of length $N^{-46}$ in that disk with exceptional
fraction $1/2$. The disk is inside the required mass scale
$\beta^{-501/2000}$ at the selected zeros in $(m_-,m_+)$.
Transport back by the preceding relative bound. No lower bound
of constant or inverse polynomial size on $|\delta|$ follows.

There are rational masses $m_N\in(m_-,m_+)$ at which (10) and
the same disk conclusion hold and
$$
 \boxed{\begin{aligned}
 \widehat\delta(m_N)&\ne0,\qquad
 \left|\frac{N a_{r,u}(m_N)\mathfrak L_t(1)}
                    {(1+m_N)\delta(m_N)}\right|<N^{-1},\\
 |m_N/g^2+\alpha_*|&\le3r^{-1/4}.
 \end{aligned}}                                                      \tag{11}
$$
Indeed at a real scalar zero the displayed ratio is continuous
and zero. One can choose a rational point within $N^{-40}/4$
by strict tests. For an effective finite-prefix convention, omit
the scalar requirement if no range passes or if the endpoint cap
condition cannot be certified with fixed slack, for example by
$13g^2<1/5184$, using $0<\alpha_*<10$ from axial selection §3.
Require the two endpoint signs to be strict with margin
$g^2r^{-1/4}/2$, certifying with enclosure width
$g^2r^{-1/4}/4$. To guard against an exceptional common zero at a
small cutoff, first cover $[m_-,m_+]$ by intervals on each of
which either $a_{r,u}$ or all the distances to the roots exceed
the following thresholds in modulus:
$$
               g^2 N^{-25},\qquad N^{-40}/2 ,
$$
respectively. This can be implemented as a bounded approximation
to the minimum over that interval of
$$
 \max\left\{
   \frac{|a_{r,u}(m)|}{g^2 N^{-25}},
   \frac{\min_{Q,z:\,Q(z)=0}|m-z|}{N^{-40}/2}
 \right\}.
$$
Enclose that minimum to width $1/8$, demanding certified value
above $1$. This passes eventually with slack: within $N^{-40}$
of a root the proof of (7) gives $|a_{r,u}(m)|/g^2>N^{-22}/2$
by (6) and avoidance of (8). Outside those neighborhoods the
second entry is at least two. The minimum is computable by finite
nets using the polynomial representations and positivity of
$Z_N$ on the compact cap. If any preliminary test fails, take only
a regular rational mass in the cap, possible by the nonzero
polynomial degree theorem. Otherwise dovetail rational trials
for (11) at distance greater than $N^{-40}/4$ from every root,
inside brackets of length below $N^{-40}/4$ with strict opposite
endpoint signs of $a_{r,u}$. Such brackets exist by continuity,
the opposite signs and the finite number of zeros of the nonzero
polynomial $Z_N a_{r,u}$. All tests terminate. At large cutoffs
(7) gives the claimed disk and (10) for the chosen points.
No feasible complexity bound is asserted.

## 6. The remaining signed comparison

The proved reduction on these rational masses is
$$
 \left|\frac{NP}{\widehat\delta}
   -\frac{N\,\mathfrak L_t(X_{r,u}+V_{r,u})}
                 {(1+m_N)\delta}\right|<N^{-1}.                     \tag{12}
$$
It is an exact equality with zero error at the real scalar zeros.
The full insertion of $X_{r,u}$ sums all sites and all times,
including collisions. Estimate (4) covers a local insertion in
the middle of a history. The difference fields in physical
insertion (8) are also present. Neither (4) nor (10) controls
the remaining signed sum relative to $|\delta|/N$. Both $P$
and $\widehat\delta$ are nonzero at the selected points. The
splitting parameter cannot change the physical ratio. This leaves
the full B08.3.5 residual and B08.4 trajectory open.
