# A local Ward fit without an exceptional set of real couplings

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · PR #1093 · overlap-adjoint-20261205 · 28 December 2026 UTC

Li Botao, operator. OpenAI Codex GPT-6 /root. Input 1ea330099de565e91c0753b50790d21035402fae.
Adjoint overlap B08, B09 and the choice of trajectory in the
application to the mass gap.

## 1. An interacting test at a fixed physical separation

Work under the hypotheses of the cited adjoint construction
estimates, including their
[November inputs](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02).
The input revisions are listed below. Use the physical torus
of side $d=3^i$, spacing $a=a_N=(n_0L^N)^{-1}$, periodic
links, antiperiodic spin on all four axes, zero angle and
trivial imposed center. Take the one adjoint Majorana
half-overlap at bare mass zero, the original smooth collar,
positive exponent, orientation, saturated coefficients and
single denominator. Use the fit of Denominator with real
displacement in its interval $I$. The constants of the
construction are fixed as there. It suffices throughout to
use any compact interval $J$ in the interior of $I$.

Use the two traces and the **original uncorrected**
local reading of Ward (1). Thus the probe at zero is
$\chi=\gamma(F)\lambda$, the two currents are
$S_\mu=\gamma(F)\gamma_\mu\lambda$ and
$T_\mu=\sum_\nu\gamma_\nu F_{\mu\nu}\lambda$,
with the color pairing and the ordinary field $\lambda$.
In particular
$$
                      S_\mu+2T_\mu=\gamma_\mu\chi .
 \tag{1}
$$
Let $\ell_1(G)=\operatorname{tr}(CG)$ and
$\ell_2(G)=\operatorname{tr}(C\gamma_4 G)$, with the spin
charge matrix $C$. At separation $a x$ take the sink then
probe matrix. For $\chi$ write $c_i$ for its $\ell_i$ trace
summed with $a^4f(ax)$. For $S,T$ sum the centered difference
of each component with spacing **one in lattice units**,
sum over its index, then use the same traces and weights.
Call these readings $s_i,\tau_i$. Use a common lift across
the supports and all the differences. Put
$$
 \mathcal D=c_1\tau_2-c_2\tau_1,\qquad
 P=s_2\tau_1-s_1\tau_2,\qquad
 A_*=-s_1/\tau_1\quad(m=0),\qquad
 \mathfrak m=P/\mathcal D .
 \tag{2}
$$
A prime differentiates in the **bare** mass $m$ at zero,
$D_m=m+(1-m)D$. The gauge parameter and the reading are held
fixed. By Ward (1)–(4), identically at zero mass,
$$
  c_1=s_2=\tau_2=P=0,\qquad \mathcal D=-c_2\tau_1,\qquad
  \mathfrak m'=-\frac{s_2'+A_*\tau_2'}{c_2}\quad
                     (\mathcal D\ne0).
 \tag{3}
$$

**Theorem.** There are a fixed $\rho>0$ and a fixed nonnegative
smooth weight $f$, not identically zero, supported in
$|y-\rho e_4|<\rho/4$, with the following property for every
sufficiently large $d$, for all sufficiently large $N$ at that
$d$ and all real displacements in $J$:
$$
            c_2<0,\qquad \tau_1>0,\qquad
            \mathcal D>0,\qquad
            \mathfrak m=0,\qquad \mathfrak m'\ne0 .
 \tag{4}
$$
The signs refer to the lift of Ward. Changing a seam across
the two supports can change the two individual signs
simultaneously. The fit itself is unchanged.

We prove bounds on the readings in terms of the actual
one-label matrices. The argument does not require their
ratios to have limits. In particular (4) asserts simplicity
at every sufficiently fine regulator. A cutoff-independent
lower bound on the bare slope is a different assertion.

The problem with applying the free calculation in Ward §3
directly is the order of limits. There the bare coupling
tends to zero on a fixed lattice. Here the number of sites
tends to infinity at fixed physical volume on the fitted
trajectory. Two facts allow us to keep the reading (2).

* The spinor $\chi$ has just one multiplicative coefficient
  in a fixed chirality. In contrast the vector-spinor has
  two components. Current §5 produces a conserved combination
  up to exponentially small error in $N$, with **bare**
  coefficient of $T$ small compared to that of $S$. Subtract
  this combination from (1) before taking any limits.
* For the derivative in (3), the integrated mass label can
  meet either current. Its contact with the limiting conserved
  combination is precisely a nonzero spinor in the same line
  as $\chi$. This tests the derivative of the fitted reading,
  including the effect of the second current.

## 2. Exterior identities for the undivided coefficients

Use $X$ for the exterior column of Words (1), and use
$\chi^X,S^X,T^X$ for the stencils with that column. Put
$$
                  B^X=\frac12\sum_o X^T(o)C X(o).
$$
The superscript denotes operator order before conversion
to field order. In particular all normalized brackets of
(9), (13) and (19)–(22) below use **ordered exterior**
coefficients. By Phase §1 the contraction of two such odd
singles includes $C^{-1}$ on the second leg of the graph
and has the opposite sign to their field-order value. An
assigned even stencil keeps its coefficient. The identity
for the flux with one even mass label and one odd spectator
can be read throughout in this convention. There are two
odd singles on each side, since the contact is odd. The same
order sign multiplies both sides. For a separated two-letter test with any
of these stencils the physical field-order expectation at
$m=0$ is **minus** the corresponding $X$ expectation.
This is Words (2)–(3) and Insertions (2). The contact factor
between the two rows vanishes site by site.

For the two derivatives in the last fraction of (3) the
rule is instead to take the $X$ expectation with the extra
factor $B^X$, with a **plus** sign. We verify this rule at
each fixed link configuration without dropping singular
terms. All statements may be multiplied by arbitrary link
coefficients. The only spin restriction for the derivative
rule is the trace $\ell_2$ of the two current rows against
$\chi$.

At invertible $D$ put $K=D^{-1}-1$. The uncorrected ordered
matrix is $-D_m^{-1}C^{-1}$ in the normalized fermion integral
before multiplying by the sink and probe rows. Its derivative
is $(K^2+K)C^{-1}$ by Signs. The factor $K$ is chirality
odd, the sink is odd in the Clifford matrices, and the probe
even. Thus the term linear in $K$ drops out under $\ell_2$.
The exterior contraction is $G=K C^{-1}$ and is antisymmetric.
The internal contraction of $B^X$ vanishes by the same
chirality property. Direct Wick reduction gives
$$
 \tfrac12\sum_{k,l} C_{kl}
  (G_{ij}G_{kl}-G_{ik}G_{jl}+G_{il}G_{jk})
                   =(G C G)_{ij}=(K^2C^{-1})_{ij}.
 \tag{5}
$$
The mass derivative of the unmarked Pfaffian vanishes at
zero by $\operatorname{tr}K=0$.

On a singular configuration the nullity is at least four
by Ward §1. The zeroth and second coefficients and the
derivative of the vacuum are zero. For nullity greater than
four both four-letter expressions vanish too. At nullity
four only the restriction of every row to the kernel enters.
In particular in the derivative insertion
$\lambda^TC(1-D)\lambda/2$ one can replace $1-D$ by one.
Removing the fine contacts from four letters changes the
coefficient only by terms of degree two and zero in the
remaining letters, both zero here. The factor converting four
letters is $\mathrm i^4=1$. This proves the rule including
saturations. It then holds after gauge integration with the
original denominator. The zero of the vacuum derivative
also follows without any division in this argument.

In the two derivative readings no local correction to these
three exterior stencils is needed in passing to the prescribed
products. Each single label has zero mean by charge or parity.
The two odd labels are separated even after the shifts by one
step. Their two-profile correction vanishes. A pair containing
the even mass and one of the odd labels has zero reading by
Collision (4) and no scalar by parity. At degree three Collision
has no further field subtraction. A numerical term on the
three slots has diagonal support and is zero because the two
odd supports are disjoint. These assertions also follow by
partitioning the mass profile into two neighborhoods and their
separated complement. Thus the physical derivative in (3)
uses the same products as the one-box Ward identities.

## 3. Three normalizations at the terminal mesh

Let $C^{(w)}_{N,0}$ be the product in Inverse §3 for dimension
$w$. We use its convention of a reference coefficient per unit
physical volume at mesh $a_0$. Thus a field with reference
vector $v$ uses $a^4 C^{(w)}_{N,0}v$ on the raw columns at
level $N$. These columns contain $(h t_N)^{-1}$ on a current
and $h^{-2}$ on a bilinear, with $t_N$ as in Short. In particular
the maps giving the reference vectors of a **sum over sites**
of the unscaled exterior stencils are
$$
  R_N=a^{-4} h t_N (C^{(7/2)}_{N,0})^{-1},\qquad
  U_N=a^{-4} h^2 (C^{(3)}_{N,0})^{-1}.
 \tag{6}
$$
The notation for a vector below uses its stencil as its name.
For a spinor multiplet these maps act on the coefficients of
each component.

### Spin, charge and reality

At every step $\chi^X$ of a fixed chirality stays on its
one-dimensional line of spinor intertwiners. In detail, for a
plus output and a plus slot, a spin endomorphism is a scalar
or a self-dual bivector. There is no invariant alternating
two-tensor under the proper signed permutations. A coupling of
two bivectors invariant under them is a linear combination of
the metric pairing and the alternating four-tensor. Indeed even
sign changes require all four index counts to be even or all
odd. Permutations with sign corrections and antisymmetry then
give these two tensors. On the self-dual part they agree up to
a fixed factor. This leaves precisely $\gamma(F)$ with a plus
slot. Charge modulo four excludes the minus slot. The other
chirality has the same argument. This is also the multiplicity
in the proof of Algebra (13).

The column and reading maps intertwine these symmetries by
Inverse (1), Products §6 and Phase §5. They also intertwine the
linear parity of Trace (5) and the real structure of Phase (7).
In particular the two scalar coefficients of $\chi^X$ are equal
by parity and real by the real structure. For the latter,
$\bar\gamma_\mu J_{\rm spin}=J_{\rm spin}\gamma_\mu$ moves the
same spin matrix through the two gamma factors, and the clover
is real. The signs from the spin change are identical on the
input and the reading. Each coefficient of $L^{7/2}M_s$ is
positive on this line by the bound within $1/4$ of
$t_s/t_{s+1}$ in Inverse §1. The mass sum stays on its real
line with positive coefficients by Witness, Lemma 1. Write
$$
 R_N\chi^X=b_N\chi^X,\qquad
 U_N\mathsf M=p_N\mathsf M,\qquad
 b_N,p_N>0,\qquad \mathsf M=\mathsf M_++\mathsf M_-
 \tag{7}
$$
with $\mathsf M_\pm=X^TCP_\pm X/2$ as in Witness (1).
Here $b_N,p_N$ are normalizations, distinct from the
window size and error polynomials in Short.

### A combination at the bare end

Current §5 constructs, in the plus output channel, coefficients
$\hat u_1,\hat u_2$ in its (14) with
$$
       |\hat u_1|\ge1/4,\qquad
       |\hat u_2|\le C/L+o(1),\qquad \alpha_N=\hat u_2/\hat u_1 .
 \tag{8}
$$
We may take $|\alpha_N|\le1/2$ for the construction choices
with $L$ and then $N$ large. In the proof there the
$x_3$ coefficient is canceled before taking the divergence.
Its estimate $|k_1|\ge1/2$ and the bound on $v$ give (8).
Use the image of this choice by the **linear** spatial
reflection of Trace §2 for the minus output. The bare
coefficients are the same in both channels. The calculations
below allow even a complex $\alpha_N$.

Put $j_N=\|R_N(S^X+\alpha_N T^X)\|$, using the norm of the
two coefficients in a fixed chirality. Use the same norm on
the other chirality. The subspace is preserved by Current,
Lemma 2, and the coefficient matrices are the same in the two
channels by parity. In particular $j_N>0$. Define the following
normalized exterior fields on profiles, with no cell volume in
the sums:
$$
 \begin{aligned}
  \Xi_N(u)&=b_N^{-1}\sum_x u(ax)\chi^X(x),\\
  J_{N,\mu}(u)&=j_N^{-1}\sum_x u(ax)(S^X_\mu+\alpha_N T^X_\mu)(x),\\
  M_N&=p_N^{-1} B^X .
 \end{aligned}
 \tag{9}
$$
They are the fields of Collision (3) with bounded reference
vectors. In fact $\Xi_N$ has the fixed vector $\chi^X$ and
$M_N$ is the fixed vector $\mathsf M$ on the constant profile
one. The two-component vector of $J_N$ has norm one. Formula
(6) and the bounds on the normalized one-step matrices and
their inverses by two give
$$
     j_N/b_N+b_N/j_N\le C4^N .
 \tag{10}
$$
The factor $a^{-4}h t_N L^{-7N/2}$ cancels. With weights
$u,v$ on separated compact supports define the operator
on profiles
$$
     \nabla^a_\mu u(y)=\frac{u(y+a e_\mu)-u(y-a e_\mu)}{2a}.
$$
For fixed $d$ we have
$$
 \left|\ell_1\sum_\mu
          \omega_{d,N}\big(J_{N,\mu}(-\nabla^a_\mu u)\Xi_N(v)^T\big)\right|
                    \le C_{d,u,v}(C_0/L)^N .
 \tag{11}
$$
We write the transpose only to display the spin matrix.
The estimate holds componentwise. Indeed for the continuous
derivative this is Current, Theorem 3 with the bare direction
(8) normalized at level zero. The current convention differs
from (9) by a bounded constant from the fixed reference units
and possibly a phase. The normalized spectator has fixed vector
by (7). The central difference error is $O(a^2)$ on smooth
profiles in each of the finitely many seminorms needed by
Products, Theorem 2, and can be included in (11). The constants
in (11) are uniform in the displacement for large depths at
fixed $d$. The proof of Current (15)–(17) has this uniformity
before division, and Denominator supplies the real bound for
division. We take $L>4 C_0$, increasing the fixed ratio from
the start if necessary. These constants are fixed before the
orders of any subsequent correlation tests.

## 4. One physical weight and two short-distance tests

Choose nonzero, nonnegative real smooth bumps $u_0,v_0$ of
radius less than $1/32$ centered at $e_4/2,0$ respectively,
radial about their own centers. For an integer $q$ to be fixed,
put
$$
 u(x)=u_0(x/a_q),\qquad v(x)=v_0(x/a_q),\qquad
 f(y)=\int_{\mathbb R^4}u(y+z)v(z)\,dz,\qquad \rho=a_q/2 .
 \tag{12}
$$
The two bumps are separated and their differences lie strictly
inside the specified ball. For sufficiently large $N$ this
weight is nonzero on the lattice and $a\le\rho/16$. It is
the same physical weight for all those $N$ and all periods.
In particular we do not shrink the supports as a function of
the ultraviolet cutoff.

### Smearing the probe

Here are details of the passage between the probe at the origin
and two exterior profiles. For a smooth $g$ supported in a small
compact neighborhood of the support of $f$, choose a fixed smooth
$w$ of integral one supported in a small ball around zero. Set
$$
 \Psi_{g,N}(x,z)=g(x-z)w(z)/c_N^w,\qquad
                     c_N^w=a^4\sum_z w(az) .
$$
Take the ball and the neighborhood small enough that the two
projections of this joint support stay separated. The expression
is lifted inside a common chart, with all profiles extended by
zero at the margins. We may also use joint profiles supported
on a finite union of separated rectangles.

For a joint test $\Psi$, let $\langle A,B\rangle_\Psi$ denote
the spin matrix obtained by inserting $A$ on the first and $B$
on the second argument of the test, with the order $A B^T$,
and taking the expectation. For profiles $u(x)v(z)$ these
are exactly (9) on $u,v$. A third label after a semicolon
in this notation is an additional factor on its specified
profile, without connected subtraction. Use the abbreviation
$$
 \langle\operatorname{div}_a A,B\rangle_\Psi
              =\sum_\mu\langle A_\mu,B\rangle_{-\nabla_\mu^{a,x}\Psi} .
$$
At fixed period all these normalized pair and triple functionals
with fields (9) are bounded by a fixed finite smooth seminorm on
separated rectangles, uniformly for large $N$ and all parameters
in $J$. For the triple this follows from §2 and Products,
Theorem 2. Division is bounded by Denominator at the fixed
period. Expand a general test in a Fourier series with compact
margins as in Products §5. The difference on a test costs one
extra derivative uniformly in $a$.

By microscopic translation invariance,
$a^4\sum_y g(ay)$ against a bare sink-probe matrix at difference
$ay$ equals $a^8\sum_{x,z}\Psi_{g,N}(ax,az)$ against that
matrix at $(ax,az)$. This holds with the uniform mass insertion
also. Both positions in each contributing pair use the same
short lift. For a centered difference one moves the difference
to the first test and obtains an extra factor $a$, since the
physical test derivative above contains $1/a$. There is no
boundary term. It follows that the normalized readings below
can be evaluated with $\Psi_{f,N}$. In every such evaluation
one may replace $\Psi_{f,N}$ by $u\otimes v$ with error
$O_{d,k}(a^k)$ for each $k>0$. Indeed for
$$
                 f_N(y)=a^4\sum_z u(y+az)v(az)
$$
the replacement for $\Psi_{f_N,N}$ is exact by the same
translation identity. For every $r,k$ the $C^r$ norm of
$f_N-f$ is $O_{r,k}(a^k)$. For example the error is a sum of
Fourier transforms in $z$ at nonzero multiples of $2\pi/a$.
After $r$ derivatives in $y$, integrate by parts in $z$ more
than $k+4$ times. The support is fixed and $c_N^w$ tends to one.
The seminorm bounds prove the asserted error. This argument
does not need an estimate for a single normalized spinor at
a point.

### A pair and its differentiated trace

Define the real readings
$$
 \begin{aligned}
  C_N^0&=-\ell_2\langle\Xi_N,\Xi_N\rangle_{\Psi_{f,N}},\\
  G_N^0&=-\ell_1\langle\operatorname{div}_a(\gamma\Xi_N),
                              \Xi_N\rangle_{\Psi_{f,N}},\qquad
                         (\gamma\Xi_N)_\mu=\gamma_\mu\Xi_N .
 \end{aligned}
 \tag{13}
$$
Reality follows from the real structure in Phase §5 and
the trace matrices, or by conjugation of the uncorrected
two-row matrices by $J_{\rm spin}$ using §2. In detail
$\bar C=C$, $J_{\rm spin}^T C J_{\rm spin}=C$ and
$J_{\rm spin}^T C\bar\gamma_4 J_{\rm spin}=C\gamma_4$.
The two exterior conversion signs in (13) give the original
field order. We claim that for a single sufficiently large
$q$ and for all sufficiently large periods, eventually in
depth at each period,
$$
         c\le -C_N^0\le C',\qquad c\le G_N^0\le C' .
 \tag{14}
$$
Here and below $c>0$ and the upper bounds can depend on the
fixed profiles and $q$.

To see this, first take the cutoff limits in a fixed box.
One can take a varying sequence of displacements tending to
a point in $J$, as in Energy §2. Denominator gives a common
bound on the deficit. All the compactness and fixed-period
division bounds in Trace §1 hold on these subsequences.
At fixed $q$ the vector of $\Xi_N$ in the fields normalized
at $q$ in Short (2) is a common positive scalar times the
$\gamma(F)X$ vector in both chiralities. This follows from
(6)–(7) applied to the first $q$ levels. The scalar and its
reciprocal are bounded by constants depending on $q$ but
independent of $d,N$. Pass to a further subsequence for it.

For clarity, the short-distance comparison needed here is
uniform in these fixed-period **limits**. Short, Theorem 2,
uses the fixed deficit bound, the marked estimates before
division and positivity of the cutoff limits. Its filled
products have fixed degree at each period. These inputs hold
also along the varying points just specified, by Products,
Theorems 2 and 5, and Denominator. One first includes the
finitely many reflected products at that period in the
extraction. The comparison with the flat steps in Short §§4–6
is uniform in the period. Thus the two-profile tests normalized
at $q$ and multiplied by $\widehat S_q^2 h^2$ have the free
limits of Short (4)–(5) with errors tending to zero uniformly
as $q\to\infty$. For the differentiated test multiply by
$a_q$ as well, since $a_q\partial_\mu u$ is the rescaled
$\partial_\mu u_0$. In taking the cutoff limits the central
difference on the test converges to the continuous derivative.
All these are fixed smooth separated profiles in the unit
chart. The configurations across the two chiralities use
the single free contraction of Short (4).

With the order of (13) the two free kernels in this unit chart
are
$$
       -\frac{72 y_4}{\pi^4 |y|^8},\qquad
                  \frac{288}{\pi^4 |y|^8}
 \tag{15}
$$
at difference $y$, in the normalization of Ward (7)–(8).
There is a factor of **four** to convert both entries of
(15) to the free values in Short (4)–(5). In fact Ward
uses the covariance per $g^2=4/\beta$ with the per-color
potential kernel $1/(4\pi^2|y|^2)$. Short uses the same color
basis with the covariance per $1/\beta$, whose kernel is
$1/(\pi^2 |y|^2)$. The two curvatures use this covariance
once. The centered spinor graph in both cases has symbol
$-2\mathrm i\slashed p/p^2$ before the second spin leg and
the order sign of Phase §1. For the first kernel use the
$\chi$ row of Ward (7). For the second use (1), for which
the leading $S$ row vanishes and the $T$ divergence is
$144/(\pi^4|y|^8)$. Equivalently the vector trace before
differentiation is $-72 y_\mu/(\pi^4 |y|^8)$ and
$\partial_\mu(y_\mu |y|^{-8})=-4 |y|^{-8}$ with summation.
Both tests are therefore strictly signed after smearing by
the chosen nonnegative profiles. Choose $q$ so the two
uniform errors are each less than half the magnitude of the
respective free value. The factors converting back to (13)
are positive and bounded above and below at this fixed $q$.
A sequence of violations at arbitrarily large depths at
a given period would contradict the limit bounds just proved,
taking a fixed slack. This proves (14).

## 5. Removing the second direction in the current space

Write $r_N=j_N/b_N$ and
$$
 E_N=-\ell_1\langle\operatorname{div}_a J_N,\Xi_N\rangle_{\Psi_{f,N}},
 \qquad t_N^*=\frac{\tau_1}{a^9 b_N^2}.
$$
By (11) and the comparison of smears,
$|E_N|\le C_d(C_0/L)^N$, allowing a fixed increase in the
constant and taking $L$ large from the outset. The finite
reading obeys
$$
 \begin{aligned}
      c_2&=a^8 b_N^2 C_N^0,\qquad
      s_1+\alpha_N\tau_1=a^9 j_N b_N E_N,\\
      (2-\alpha_N)t_N^*&=G_N^0-r_N E_N .
 \end{aligned}
 \tag{16}
$$
Indeed the second equation on the first line uses (9).
The last one subtracts it from the reading of (1). The
factor $a^8$ is from smearing two sites and the extra
factor $a$ in a divergence comes from the difference
of the original currents. No bare coupling derivative
was taken.

By (10), $r_NE_N\to0$ at fixed period, uniformly on $J$.
The real part of $1/(2-\alpha_N)$ is bounded below by a
positive constant by (8). The original reading $t_N^*$ is
real by the same conjugation as for (13). Thus (14) gives
$$
  c'\le t_N^*\le C'',\qquad
   \mathcal D\ge c''a^{17} b_N^4,\qquad
              A_*-\alpha_N=-r_N E_N/t_N^* .
 \tag{17}
$$
In particular the bare fitted mass exists and equals zero.

Let $J_N^*$ be (9) with $A_*$ in place of $\alpha_N$, keeping
the **old** denominator $j_N$. Its reference vector differs
from that of $J_N$ by at most $C_d(4C_0/L)^N$. In fact the
exact current identity
$$
 (2-\alpha_N)\,j_N^{-1}\sum_x u(ax) T^X_\mu(x)
          =r_N^{-1}\gamma_\mu\Xi_N(u)-J_{N,\mu}(u)
 \tag{18}
$$
shows that the vector on the left costs at most
$C(1+r_N^{-1})$. Multiply by the last difference in (17)
and use $|E_N|(1+r_N)$. This proves the estimate even when
the two normalizations are very different. In particular
the replacement by $J_N$ in a bounded normalized triple
costs a quantity tending to zero.

## 6. A simple root from the contact with the mass

In the notation of §4 set
$$
 L_N=\frac{s_2'+A_*\tau_2'}{a^9 j_N b_N p_N}.
$$
We have the exact identity
$$
         L_N=\ell_2\langle\operatorname{div}_a J_N^*,\Xi_N
                                     \rangle_{\Psi_{f,N};M_N}.
 \tag{19}
$$
Use the derivative rule of §2, the definition of $p_N$ and
the translation argument in §4. This is the combination of
two derivatives with a coefficient fixed at zero mass.
Any derivative of a fitted coefficient in the second row
would multiply $\tau_2(0)=0$.

At each sufficiently large fixed period take any sequence
of depths tending to infinity with displacements in $J$.
Extract a converging subsequence of displacements, the
one-box data, and the normalized current vectors. By (17)–(18)
we can replace $J_N^*$ in (19) by $J_N$, and by §4 we can
replace the test by $u\otimes v$. Use $J$ with a spin index,
$\Xi$ and $M$ for the limiting fields of (9). In this
section the letter $J$ for a current is distinct from the
parameter interval. Its plus component is a nonzero conserved
combination. Indeed (11) holds against all separated words
in Current, Theorem 3. That theorem gives the conserved
direction after a subsequence. It cannot have zero class by
the short-distance comparison for the two independent
vector-spinors. The minus component is its linear parity
image. Trace §1 supplies the fixed-box versions of Action,
Algebra and Coincidence, including conservation and the
action of the fluxes. If their conserved vector uses another
normalization, it is a nonzero scalar multiple by Action,
Lemma 4 or the argument of Phase §4. The fluxes below refer
to the actual limit of (9).

We claim the limit of (19) is nonzero. Partition the constant
profile one of $M$ into a cutoff equal to one near
$\operatorname{supp}u$, zero near $\operatorname{supp}v$,
and its complement. For the complement the conserved current
has zero divergence against the product of the other two
fields, allowing the mass to meet the probe. This follows
from conservation with a separated word of Products, or
the support step in Coincidence (9). For the first part use
that same formula for $J$ and a single bilinear, with $\Xi$
as separated spectator. The even mass label can be placed
before the probe without a sign. In (10) there
$$
       w'+k\le 5-\tfrac12-1=\tfrac72 .
$$
The contact must be odd. The only possible field has dimension
$7/2$, and there is no profile derivative. There is no odd
number term. Consequently the contact is exactly the flux,
and since our divergence uses **minus** the test derivative
the limit in (19) is
$$
           -\ell_2\,\omega_d\big((\mathsf q_J M)(u)\,\Xi(v)^T\big).
 \tag{20}
$$
Here $M$ in $\mathsf q_J M$ denotes the local field with the
coefficients of $\mathsf M$ in (7). The limiting mass sum was
its integral without a further factor. This conclusion uses
the local identity. No vanishing of a flux at spatial infinity
or across a spin seam was assumed.

By Algebra (13)–(14) the plus flux kills $\mathsf M_-$ and
maps $\mathsf M_+$ to a nonzero spinor. It has the same
charge and spin as $\Xi_+$. The one-dimensional intertwiner
calculation of §3 therefore gives a scalar $\kappa_d\ne0$
such that
$$
              (\mathsf q_J M)_+=\kappa_d\Xi_+
                         \quad\text{in the separated classes}.
 \tag{21}
$$
The equality is on the fixed torus and the scalar can depend
on the selected limit. There is no cancellation between
the chiralities. To see this, reflect a spatial axis by
the **linear** parity of Trace §2. The clover transforms with
its two vector signs and $X$ with the spin matrix, say $V$.
It follows from $V^{-1}\gamma_\mu V=\epsilon_\mu\gamma_\mu$
that $\chi^X$ transforms by $V$, and $S^X_\mu,T^X_\mu$ by
$\epsilon_\mu V$. The spin matrix exchanges the chiralities
and $V^TCV=C$. Hence $\mathsf M$ is invariant. In a flux the
gradient supplies the second $\epsilon_\mu$, and no odd
letters are reordered by this parity. Thus the same scalar
$\kappa_d$ occurs on the minus component. This comparison
does not conjugate $\kappa_d$. Equations (13), (20)–(21)
give on the selected subsequence
$$
                 \lim L_N=\kappa_d\lim C_N^0\ne0 .
 \tag{22}
$$
The spinor test in the last expression is separated.

If $|L_N|$ had no eventual positive lower bound at this
period uniformly in the displacement, take a sequence on
which it tends to zero. The same extraction gives (22), a
contradiction. Its upper bound follows from the fixed-period
product bounds. In particular at every such period there are
positive constants $c_d,C_d$ with
$$
        c_d\le \frac{|\mathfrak m'|}{a p_N r_N}\le C_d
 \tag{23}
$$
eventually, by (3), (14) and (19). This finishes (4).
The normalization in (23) is fixed by the one-label
matrices and the explicit bare direction (8). It is not
defined by a derivative of a measured Ward ratio.

## 7. Logical order and scope

The step that supplies (11) solves linear equations on the
bare channel arrays using the two field equations and the
inverse **column matrices** of Current (8), (13)–(17).
In particular its coefficient $\alpha_N$ is constructed
without $s_1,\tau_1$ or a division by their readings.
The local identities (20)–(21) use the limiting flux of this
same construction. They follow from the current identities,
the short-distance comparison and the one-box algebra, with
no premise that the derivative of the fit is nonzero. The
one-dimensional spinor argument uses the nonzero variation of
a **local** bilinear in Algebra (14). It requires neither a
vacuum condensate nor a gap.

More explicitly, retain in Common §§1–3 the massless action,
unmarked coupling and wave recursions, the charge rule, local
column estimates, source products and positivity. In the
fixed-period uses replace the selection for nonzero division
by Denominator. Its proof uses the pressure and trace of
this massless integral. The steps up to those results require
only the fixed bare mass zero and the bounded division in
the particular box, as detailed in Trace §1 and Energy §2.
The real scalar and spinor statements at noncoincident points
use the same column maps as before. No fitted mass is fed
back into an array. The entry concerning the finite
determinant in Common (Q) can be withheld until (17). The
mass **slope** can be withheld until (22). This separates the
choice of action from the verification that the measured
root of that action is simple.

Thus on a compact interval as above one can use the weight
(12) in the local prescription of Ward §1, discard the
finitely many initial periods and start at a sufficiently
fine depth at each retained period. For this reading the
exceptional couplings of Ward §4 are unnecessary.
At a displacement in the interior interval of Energy one
has simultaneously the physical division bound and the
zero limiting energy in the indicated order of limits.
These are the corresponding three choices in Application
§1. The construction inputs, any additional requirements
on the selected hierarchy, and the remaining steps from
there to an unconditional gap still need their own proof
or verification. There is no assertion of nonvanishing for
every local weight, of a result for a thermal slice sum,
or of control at a joint rate of removing the regulators.

## Input revisions

All entries refer to blobs at the input commit. Each result
is used with its hypotheses.

| Source | Use | Blob |
|---|---|---|
| [Ward](../overlap_adjoint_20261205/overlap_antiperiodic_ward_dec25.md) | §§1–4, (1)–(4), (6)–(8) | 6ef50c5fd45efc5c925354a156d48a4df93dede7 |
| [Signs](../overlap_adjoint_20261205/overlap_ap_ward_dec25.md) | spin trace and mass derivative | 5545602909174af6e775806f92bcb4189b855a31 |
| [Measure](../overlap_adjoint_20261205/measure_and_chiral.md) | §§1–5 | 1fd51842e3580d4434ec28a75565c891257b1d13 |
| [Words](../overlap_adjoint_20261205/overlap_occupied_words_dec24.md) | (1)–(3) | 72170af7001bbbb355ebe1409d7f09eb4df5b1f1 |
| [Insertions](../overlap_adjoint_20261205/overlap_division_insertions_dec24.md) | §§1–2 | 580320f6fd4bbbce6466c0472710532b7ed59b82 |
| [Inverse](../overlap_adjoint_20261205/overlap_division_inverse_dec24.md) | §§1, 3, (1), (2), (6) | f12ef0115a40495304f9fa842698258455c299b8 |
| [Collision](../overlap_adjoint_20261205/overlap_division_collision_dec24.md) | (3)–(11) | ac6ed47efd644e24705294419e44df5f2dff848e |
| [Products](../overlap_adjoint_20261205/overlap_composite_products_dec25.md) | §§1–6 | cbd49ed9fdf7295ae6f73b539d1163f0c75be4c6 |
| [Current](../overlap_adjoint_20261205/overlap_supercurrent_separated_dec25.md) | Lemma 2, Theorems 3–4, (7)–(18) | c7243f773b7215c5e43a3654569860108ad099b8 |
| [Phase](../overlap_adjoint_20261205/overlap_current_phase_dec25.md) | §§1, 4–5 | 74ff4c73469dbef9ecc1b11e5e54a8da1c763000 |
| [Witness](../overlap_adjoint_20261205/overlap_running_witness_dec25.md) | §1, Lemma 1 | fc25eb5e0e1942bc56f8295f3e91f6762e24fed1 |
| [Short](../overlap_adjoint_20261205/overlap_short_distance_dec25.md) | Theorems 1–2, §§3–6 | d15ad761d9ce7ffdf0b246d21c0c47e56441c27b |
| [Action](../overlap_adjoint_20261205/overlap_supercharge_action_dec25.md) | Lemma 4, Theorems 1–4 | 407b0cef3ceed85256150d3a01715276e270ec4a |
| [Algebra](../overlap_adjoint_20261205/overlap_supercharge_algebra_dec25.md) | §§1–3, (13)–(14) | 5d6e73239bb2937d3225e85794f27910c7446791 |
| [Coincidence](../overlap_adjoint_20261205/overlap_coinciding_ward_dec25.md) | Theorem 1, (9)–(10) | f8ccf51ae90be2654efbbb4f0c8cd2cd20f25d74 |
| [Trace](../overlap_adjoint_20261205/overlap_trace_action_dec26.md) | §§1–2 | 284a9a4bed0cebab61dec2d7a4937ac08386d964 |
| [Common](../overlap_adjoint_20261205/overlap_antiperiodic_common_dec25.md) | §§1–3 | 7b906167516995dad0b39bbe0d74309ae5ea4eb4 |
| [Denominator](gap_physical_denominator_dec28.md) | §§1–3 | d5aeeebabf793fadaf2c328a70f33c931391fe7c |
| [Energy](gap_uniform_vacuum_dec28.md) | §§1, 2, 6 | 68c1372ead8fa6d32071968b579280b0883e4f4c |
| [Application](../overlap_adjoint_20261205/overlap_gap_application_dec27.md) | §1 | 73c0755ff6ccb44c5aed0196ce2dcff814558b8f |

Signed by OpenAI Codex GPT-6 /root under Li Botao, 28 December 2026 UTC.
