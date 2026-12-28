# The bare slope of the separated mass reading tends to two

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · PR #1093 · overlap-adjoint-20261205 · 28 December 2026 UTC

Li Botao, operator. OpenAI Codex GPT-6 /root. Input 99b37edd6e3b5ac6b60128cc560a21d0d4478b1b.
Adjoint overlap B08, B09, E07 and E10 on a particular mass
and supercurrent test.

## 1. Result in the original units

Use the fixed-ratio physical fit, hypotheses and notation of
[Fit](gap_local_ward_dec28.md), including the cited construction
results and their
[November inputs](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02).
Take $d=3^i$, $a_s=(n_0L^s)^{-1}$, $a=a_N$. Keep periodic
links, antiperiodic spin on all axes, zero angle, trivial
imposed center, the smooth collar and one massless adjoint
Majorana half-overlap with the positive exponent, the original
orientation, all saturated terms and one physical denominator.
The ratio $L$ and the slot weight $h$ are fixed sufficiently
large as in that construction. For $x_s=x+s\ell$ write
$t_s=S_s/\sqrt{x_s}$ with $S_s=\exp((\log\log x_s)^2)$.
Here $S_s$ with a level index denotes this number. A vector
index on $S$ denotes the clover current. The input pins are
at the end.

Use the one fixed physical weight $f$ of Fit (12). Thus
$s_i,\tau_i,c_i$ are the original sink-then-probe readings
and $A_*=-s_1/\tau_1$ at zero mass. The derivative is with
respect to the dimensionless bare mass in $D_m=m+(1-m)D$
at fixed gauge parameter. We will use neither a factor from
a renormalized mass derivative nor a source trajectory with
nonzero mass.

**Theorem.** For every $0<u<1$, at every sufficiently large
period $d$, uniformly on the compact displacement interval
$J$ of Fit, for sufficiently large depth at that period,
$$
       |A_*|+|\mathfrak m'(0)-2|
                      \le C_{d,J,u}\exp(-(\log x_N)^u).
 \tag{1}
$$
In particular the mass slope lies between one and three for
all sufficiently large depths at each such period. We make
no claim about the length of an interval of masses on which
the derivative stays in that range.

Fit proved a lower bound after normalizing by three one-label
matrices. The extra issue is the possible contribution of a
joint reading with the mass before taking the cutoff limit.
Current (15) bounds a single residual at separated points.
Its product with an integrated mass has the quantum numbers
of the clover spinor. Discarding the residual in that product
on the basis of separation alone would miss this possibility.
We prove that the joint reading is small **relative to the
bare clover spinor**. At high levels this uses a zero in the
flat connected contraction of the two labels. At lower levels
it uses the same one-dimensional transport in both terms.
The calculation is different in scope from the individual
coefficients in Scheduled coefficients (2). We stay at the
fixed $L,h$ of Fit, without the increasing schedule or a
limit of its plateaus.

### Normalizations

All $X$ letters below are ordered exterior operators as in
Fit §2. In particular we write the unscaled sums
$$
 \begin{aligned}
  \chi(u)&=\sum_o u(ao)\,\gamma(F(o))\cdot X(o),&
  B&=\tfrac12\sum_o X(o)^T C X(o),\\
  V(U;u)&=\sum_{o,\mu}u(ao)
        \tfrac12\big(U_\mu(o+e_\mu)-U_\mu(o-e_\mu)\big).
 \end{aligned}
 \tag{2}
$$
Here $U$ can be either $S^X$ or $T^X$ of Fit. We omit the
superscript $X$ on both. The symbol $u$ for a profile in
a formula such as (2) is separate from the rate exponent
in (1).

Let $b_N,p_N,j_N,\Xi_N,J_N,M_N$ be as in Fit (7)–(9),
so $\chi=b_N\Xi_N$, $B=p_N M_N$. For $0\le s\le N$
define $\nu_s$ by using the first $s$ matrices of the **same**
fit to carry the spinor column at level $s$ to zero, with cell
volumes included. More explicitly let $\lambda_s$ be the
positive scalar on the $\gamma(F)X$ line of $L^4 M_s^{(7/2)}$
in Inverse (1). Put
$$
  \nu_s=a_0^{-4}\prod_{0\le r<s}\lambda_r,\qquad
   \sqrt L/2\le\lambda_s\le2\sqrt L,\qquad
  \nu_N=\frac{b_N}{h t_N},\qquad p_N\le C(2L)^N .
 \tag{3}
$$
The equality follows from Fit (6). The last bound uses
Inverse (2) or Witness on the mass line. Thus at mesh $a_s$
the normalized spinor $\Xi_N$ has coefficient $1/\nu_s$
on the corresponding single column. No comparison between
the values of $b_N$ on distinct boxes is implicit here.

Write $P_s$ for a positive bound of the form
$C(1+\lceil(\log x_s)^2\rceil+S_s)^C$. Fixed factors,
powers and sums of such bounds can be absorbed in $P_s$.
It will always be clear which of $P_s$ and the mass
normalization $p_N$ is being used. In particular
$\log P_s\le C(1+(\log\log x_s)^2)$ and one can take
$P_s\le P_N$ for $s\le N$.

### The residual in question

Use Current (7)–(15) with the two charge-minus equations
$\mathcal E_1,\mathcal E_2$ for plus output. Let $k_1,k_2$
be its unit combination with $|k_1|\ge1/2$ and zero final
$x_3$ coordinate at the bare end, and write
$$
 \begin{gathered}
 w=k_1w(\mathcal E_1)+k_2w(\mathcal E_2)
       =(v_1,v_2;x_1^*,x_2^*,0),\qquad
 \hat u_i=x_i^*-v_i,\qquad \alpha_N=\hat u_2/\hat u_1,\\
       D_N^\circ=k_1\mathcal E_1+k_2\mathcal E_2-\mathcal D_N[w].
 \end{gathered}
 \tag{4}
$$
Use the linearly reflected combination for minus output,
as in Fit. The letter $D_N^\circ$ here always denotes this
residual, never the half-overlap. Its sums use the physical
profile as in Current, including the derivative in the
$v$ slots of $\mathcal D_N$. All entries of $w$ are bounded.
By Current (15) its arrays after $m=N-s$ steps satisfy
$$
           |D_s^\circ|\le C(C_* L^{-3/2})^m .
 \tag{5}
$$
The norm is the one-label channel norm, with the factor
for the sum over children already included. The estimate
also holds when using Step (5) for the profile. The channel
uses $a_s$ for the test scale and derivatives through order
three, and Step uses $\rho_s=L^{-9s/10}\ge a_s$ and tests
through order five. A single label reads descendants of
its root. Scalar extractions on this label vanish by parity.

We need two estimates. In them $\varepsilon_N$ denotes an
error bounded by the right hand side of (1), allowing its
constant to change. For fixed smooth $u,v$ of separated
compact supports in the chart of Fit (12), the estimates are
$$
 \begin{aligned}
   |\hat u_1-k_1|+|\hat u_2|&\le\varepsilon_N,\\
   \nu_N^{-1}
      \left|\omega_{d,N}\big(D_N^\circ(u)\, B\,\Xi_N(v)^T\big)\right|
                                                   &\le\varepsilon_N .
 \end{aligned}
 \tag{6}
$$
The spin matrix in the second line can be read componentwise
in the two opposite output chiralities. We use $X$ in $B$
also when it meets either odd label. The products need no
extra bare subtraction, by the calculation of Fit §2 for
the two profiles with the mass, or directly in the
nilpotent expansion below.

## 2. Transport relative to the spinor

Keep rootwise suprema with a fixed cover exponent as in
Products §1. We use Step (5) for one external profile,
including first derivatives of the profile on the descendants.
A pair with the second test identically one is a functional
on the first test. We can take the box hull of the combined
support for its test norm, and use the convention of Step
for a long list. Assign a joined term to the parent of the
first mark, with the same averaged placements in the linear
maps. A root change inside a cover costs a spare exponent
as in Short (13).

Here is a useful consequence of the odd linear estimate.
Suppose $A_s$ is a family on the roots at a level $s$,
translation covariant, of plus spin output and charge $+1$
modulo four. It transforms as a spinor with no other free
space indices under the proper signed permutations. The
opposite channel has the reflected statement. Write $A_t$
for its linear image **summed over children** down to level
$t\le s$. Then
$$
                       |A_t|\le C\frac{\nu_s}{\nu_t}|A_s|.
 \tag{7}
$$
The test is arbitrary. Covariance is a condition on the map
with that test as argument.

Indeed use the reading on the constant test, as in
Step, Lemma 4 for odd inputs. By Fit §3 it is a scalar
multiple of the $\chi$ reading, since it has the charge
and output of that spinor. At each step write the array as
the corresponding column times $c_r$ plus $Q_r$ with zero
reading. The step from $r+1$ to $r$ has
$$
  c_r=\lambda_r c_{r+1}+z_r,\qquad
  |Q_r|+|z_r|\le C_* L^{-2/5}|Q_{r+1}| .
 \tag{8}
$$
The exponent is $4-22/5$ from Step (6). This use of the
norm with the test supremum inside is the odd case of
Action (9)–(10). The principal column is that of Inverse
(1), on the actual profiles with the single-label lifts.
Multiplying by $\nu_r$ telescopes the first equation.
The contributions to $\nu_t c_t$ are bounded by a geometric
sum with ratio $2 C_* L^{-2/5-1/2}$ by (3). The same argument
bounds $Q_t$. This proves (7). In particular a small single
spinor entry at birth stays small **in these relative units**,
irrespective of the size of $b_N$.

### The joint entry of the two labels

Introduce one odd source for $D_N^\circ$ and one even source
for $B$, both of square zero. Denote the joint nonscalar
coefficient of the effective exponent by $K_s$. At the top
$K_N=0$. This convention keeps the product on expanding
the exponential also when its two letters or rows occupy
the same cell. The elementary stencils are all ordered
polynomials in $X$ after the operator conversion, with the
bracket of Current (9a) in the second equation. We do not
perform an inverse lift of the contact we are trying to
compute. The mixed step is
$$
       K_s=\mathcal T_s K_{s+1}+F_s,\qquad
       F_s=\mathcal N_s[D_{s+1}^\circ,B_{s+1}]
 \tag{9}
$$
in the notation of Products (2), where the second term
means the full bilinear coefficient, and $B_r$ is the
single-label array for the bare $B$. The parity of $K_s$
is odd and its charge is $-1+2=1$ modulo four. Thus it
has no scalar, and (7) applies to it and to each $F_s$.
All these statements are for the profile functionals prior
to evaluation.

For $m=N-s-1\ge0$ we have from (5) and (3)
$$
 |B_{s+1}|\le C(2L)^m,\qquad
                   |F_s|\le P_N (C_*' L^{-1/2})^m .
 \tag{10}
$$
In the first bound carry the unscaled sum of the raw
bilinear with $h^2$ on its column, using Witness and Inverse
(1). There is no singleton numerical term by charge.
The second bound is the coefficient estimate of Connected
(2)–(3) and Products §1. Its one step factor is at most $P_s$,
since the degree is fixed. The uniform channel bound (5)
continues to hold with the weaker test and slot moments
used in that estimate. The product estimate with the
second profile fixed to one follows by restricting Step,
Lemma 3(a). At entry use the first-integration treatment
of the flagged terms of Current §4 and Insertions §2.

The bound (10) controls the late part of the recursion.
By itself it would leave an unsuppressed contribution
at the first few steps below $N$. To treat those steps
we only need a bound on the **reading** of $K_s$. Put
$$
  u<u_1<1,\qquad K=\lfloor(\log x_N)^{u_1}\rfloor,\qquad
       q=N-K,\qquad
           e_N=P_N^{C(K+1)}t_N=x_N^{-1/2+o(1)}.
 \tag{11}
$$
Here $u$ is the rate exponent in (1). The exponent constant
in $e_N$ can increase a fixed number of times. We will prove
$$
    |\mathcal P K_{N-j}|\le e_N\qquad(0\le j\le K),
                         \quad \mathcal P=P_{7/2}(1) .
 \tag{12}
$$

To see the effect of (12), use the linear estimate on the
complement just as in (8), treating the principal reading
at every step as given. By (10),
$$
  |K_{N-j-1}|
      \le C_* L^{-2/5}|K_{N-j}|
                + C_L e_N + P_N(C_*'L^{-1/2})^j \quad(j<K).
$$
A principal input of size $e_N$ propagates with cost at most
$C_L e_N$, since the lifted column is uniformly bounded.
With $L$ sufficiently large, the two ratios are at most
$L^{-1/3}$. The geometric convolution gives
$$
       |K_{N-j}|\le C_L(e_N+P_N L^{-j/4})\quad(0\le j\le K).
 \tag{13}
$$
In particular $|K_q|\le\varepsilon_N$. Below $q$, unroll
(9), applying (7) once to each summand including $K_q$.
Using (3) and (10) gives for $s\le q$
$$
 \frac{\nu_s}{\nu_N}|K_s|
  \le C\frac{\nu_q}{\nu_N}|K_q|
       +C\sum_{s\le r<q}\frac{\nu_r}{\nu_N}|F_r|
  \le C\varepsilon_N .
 \tag{14}
$$
In fact the ratio in each summand costs at most
$(2/\sqrt L)^{N-r}$. These bounds on the combined array
are the reason to work in the spinor line before estimating
a product with a spectator.

## 3. Flat comparison in the last $K$ steps

We prove (12) and the first line of (6). All calculations
of constant and linear readings in this section are on
local lifts. Constant spinors here are tests of coefficients
and are never imposed as a new spin boundary condition.

### Reduction to quadratic forms

Use the axial quadratic forms and their covariantization
$\mathcal C$ in Short (12a)–(12c), with the flat Wick
steps (13) there. The bare model of $B$ is the actual sum
of the pairs. For $D_N^\circ$ keep the terms with one
linear curl and one letter, including their translates, with
the actual coefficients of (4). In particular

* in $\mathcal E_1$ take the linear clover and the entire
  **flat** opposite-chirality kernel $2P_+D(1)P_-$, where
  $D(1)$ denotes the half-overlap at identity links,
* in $\mathcal E_2$ take the letter times the derivative at
  identity of the **two-link** force of Bare Ward (2)–(4),
  and
* in the two divergences and the two profile terms of
  $\mathcal D_N[w]$ take the linear clovers, with the
  original differences on the original slots.

These are quadratic forms in the variables of Short (12a),
with exponentially summable coefficients. The marked inputs
agree with their covariantizations up to $P_N t_N$ in the
first-step estimates. We give details for the extra types
of terms. On the short good part expand each clover and
force about identity in the axial frame. The quadratic
Wilson action there is $\tfrac12\sum_p|f_p|^2$, with $f_{\mu\nu}$
the forward curl of the link coefficients in the $T_a$
basis. Thus the first order of the site force in direction
$\nu$ is
$$
 \frac{1+2\kappa/\beta_{\rm bare}}{2}
 \sum_\mu\big(\nabla^-_\mu f_{\mu\nu}(o)
                     +\nabla^-_\mu f_{\mu\nu}(o-e_\nu)\big).
$$
Here $\nabla^-_\mu$ subtracts the backward translate. Indeed
the derivative of the adjoint transport multiplies a zero
first variation at identity. The quadratic collar shifts
the Wilson parameter by $2\kappa$, since $r_p^2=2-\operatorname{Tr}U_p$,
and only the **shifted** log remainder has zero Hessian
by Startup §2. This stencil vanishes on a constant curl
and has the low reading of Current (11). We keep its exact
translates throughout the comparison.
The extra power of the link unit pays for the division by
$t_N$ in the remainder. The difference between a covariantly transported
endpoint and the flat one in the clover term with $D$ costs
$P_N t_N$ after the clover division, by the exponential
expansion of Rotation §2 as used in Current §4. In detail
one can truncate the link paths at $\lceil(\log x_N)^2\rceil$,
move all endpoints to the same axial frame and use the
first derivative on that ball. The variation of the kernel
and the transports costs $t_N$ times a polynomial in that
length and $S_N$. A positive tested derivative brings its
own $t_N$ times a polynomial. With zero tested derivatives
the estimate follows by the mean value theorem along the
short chart. The clover and local force remainders use the
same bounds through order six by smoothness on the chart.
The terms with $g^2$ in Current (9)–(9a) cost at most
$P_N g^2/t_N\le P_N' t_N$, since $g^2=4/\beta_{\rm bare}$.
This includes the cubic. We use $P_N'$ here just for a
larger bound of the type $P_N$. Tails of the path expansion
pay $e^{-c(\log x_N)^2}$ before fixed powers of $x_N$.
The exceptional terms at birth carry their flags through
the first integration. The bound on the differentiated
collar times the Wilson weight in Current §4 and the
compulsory gain of Startup and Insertions §2 absorb every
fixed power of $x_N$ on that part. These estimates apply
to the contribution to the step, including a joint step.
No derivative on a failed chart of a divided gauge density
is used. If computing the bare reading itself use the
unflagged chart at identity.

For $0\le j\le K$ we may therefore compute the following
readings by the composition of the flat steps with an error
at most $e_N$:

1. The constant-profile curvature and linear-slot reading of
   $D_{N-j}^\circ$ and its constant curvature and constant
   slot reading on each linear profile of Current (4).
2. The constant-profile spinor reading of $K_{N-j}$.

Here is the norm argument. Short, Lemma 3 initially gives
the comparison for sums over all roots of the absolute
norms. Use its proof for one prescribed output root with
the first label fixed to a child of that root. For a single
label there are $L^4$ choices. For a product of two labels
there are again $L^4$ choices for the root of the first.
The second root is summed with the connected cover, using
the same spare exponent as in Connected (2)–(3). More
explicitly, in a cover of size $n$ the number of candidate
second roots is bounded by $C_L(1+n)^4(1+b_s^{\rm win})^4$,
where $b_s^{\rm win}=\lceil(\log x_s)^2\rceil$. The
polynomial in $n$ is paid by the spare exponent, and the
rest is at most $P_N$. For the flat forms the corresponding
sum follows directly from the chain proof of Short (13a).
A chain joining two occurrences bounds the distance between
their roots by the sum of the slot distances and the
connecting kernel lengths in that proof. After fixing the
first root the exponential row sums on the connecting path
and the two slot norms sum over the other root. The errors
from changing window kernels to the full kernels use the
same row sums with a spare exponential as in Short
(14a)–(14b). The same argument applies to tag changes and
the cut of a long slot displacement. For terms with an
unmarked factor the proof of Short (14) uses the coefficient
bound on the anchored gas itself, hence the same root
count. This proves the version per root with the bound
$P_N$ for the single-step errors in place of the scale
polynomial there. Long lifts, including a winding spin
path, are estimated before passing to the cover.

For the linear test about a specified root of the first
label, all its possible original positions lie among
descendants. Its values there and its first derivatives
in the corresponding lattice units are bounded. For the
linear test of the slot one needs one extra moment, which
is allowed by Current §2 and the exponential weight of the
flat chains. Equivalently one may apply the one-step proof
with the moment inside the sum, bounding a distance from
the final anchor by the sum along the chain and using a
spare exponential. This argument uses no polynomial test
on a winding sector. In the actual arrays the linear test
is that of Current on a local lift. In the flat comparison
a cut of a path of length exceeding the window retains the
same tail estimate with the extra moment.

Finally take $q=N-K$ in Short, Lemma 3. All steps under
consideration are in its window and $t_q\le 2t_N$. For a
singleton the size after $j$ steps is bounded by
$P_N^{C(j+1)}$ and the remainder by the same expression
times $t_N$, by (13a) and (14) there. For two labels the
additional term in a step is the product of the two
singleton bounds multiplied by a step polynomial. With a
remainder it has the extra $t_N$, including the error made
on inputs consisting solely of flat forms. Summing the
resulting linear recursion gives the same bounds with a
larger fixed $C$ in (11). In passing to the readings,
Short (12c) and the moment bounds just given cost another
$P_N$. At identity the good indicators of the
covariantizations are one and the first curl derivative
is the linear one. Hence this is a comparison of the
actual readings.

### The two single readings

In the flat composition a constant coarse curl gives
$L^{-2j}(t_{N-j}/t_N)$ times that curl at **every** fine
position, and a constant slot gives $L^{-3j/2}$ times the
same slot. These follow from Powers §2 and Short §5. On a
linear slot use Step, Lemma 2. It is the projected linear
slot with the extra $L^{-j}$, with a possible change of
origin contributing a constant. Constant slot corrections
do not affect the test below. The projection at the
original level agrees with the slot in the prescribed
chirality through first order, by Step §2.

On a constant profile the one-curl, one-slot model of
$D_N^\circ$ on a constant curl $F_0$ is a sum of
translation-invariant difference operators on the slot.
The force row vanishes there. The first equation has the
flat kernel with symbol $2P_+ D(p)P_-$, whose constant
term is zero and whose linear term is
$P_+\mathrm i\gamma\cdot p\,P_-$. The divergence stencils
have the original centered differences. Thus on a linear
slot the readings in the two coordinates of the
$F\nabla X$ part of Current (4) are
$(k_1-x_1^*,-x_2^*)$. In this statement $O_3$ has zero
test and the first two coordinates are independent by
Current (7). The same test on a constant slot gives zero,
even if the profile multiplying each equation or each
divergence varies. Consequently on a linear profile with
constant slot the only contribution is $(v_1,v_2)$ with
an overall minus from (4). Each of the two tests therefore
acquires the common factor
$$
                L^{4j-2j-3j/2-j}\frac{t_{N-j}}{t_N}
                    = L^{-j/2}\frac{t_{N-j}}{t_N}.
 \tag{15}
$$
The first exponent counts descendants. The extra $L^{-j}$
in the profile case is just $a_N/a_{N-j}$. With one label
a flat contraction of a curl with a letter is absent.
Only the open ends enter.

Take $j=K$. The actual readings cost at most the right
side of (5) times a constant, by Current, Lemma 1 and
the test of (4) there. Hence
$$
       |(x_1^*,x_2^*)-(k_1,0)|+|v|
              \le C\big((C_*/L)^K+ L^{K/2}e_N\big)
              \le\varepsilon_N .
 \tag{16}
$$
This proves the first line of (6) without transporting a
linear **curl** through $K$ steps.

### Why the leading joint reading is zero

Take the constant-profile reading of the joint entry at
level $N-j$. For $j=0$ it is zero by definition. For
$j\ge1$ use the flat composition just established. Its
two quadratic inputs have types
$$
           (\text{curl},X),\qquad (X,X).
$$
The connected part of their product with one open curl
and one open slot uses exactly **one** letter contraction
between the two inputs. This follows either by expanding
Short (13) through degree two at every step or by
composing the Wick maps before taking that coefficient.
For the latter, linear substitutions followed by Wick
contraction compose by carrying the earlier contraction
along the open ends and adding the next one. For raw
letters use the raw contraction at the first step. Use
the projected contraction on inherited letters at each
subsequent step, exactly as in Phase (1)–(2). The same
composition identity holds with that order. In the
degree-two logarithm the product of the separate images
cancels. In particular there is no contribution with
just an internal contraction in the mass.

Put $F_0$ on the open curl and a constant spinor on the
remaining slot. The latter is at the mass. Sum over the
mass positions. For the internal slot of the first input
at a position $z$ this gives a spinor array $H(z)$, with
color contractions understood. Its precise size is not
needed. The row sums are absolutely convergent by the
exponential bounds at each of the finitely many steps.
Translation by $L^j$ fine steps in any direction leaves
$H$ unchanged on the cover. Indeed the set of mass
positions, the constant output tests and the composed
step kernels all have that symmetry. The row need not
be constant inside a block. The second choice of slot
in the mass has the same properties with its ordered
sign.

The summand at first anchor $o$ is therefore proportional
to a difference operator as in the preceding calculation,
now acting on $H$:
$$
            \sum_z A(z-o;F_0)H(z),\qquad
              \sum_b A(b;F_0)=0 .
 \tag{17}
$$
The last equality is at constant curl and constant profile.
For the first equation it is $D(0)=0$ in momentum space,
for a divergence it is the zero sum of the difference,
and for the force the row itself vanishes. The $v$ terms
are absent on the constant profile. The two slots cannot
interchange the roles of the mass and the first label
in providing the open curl.

Take the sum over the first anchor in one cell of side
$L^j$. For every $b$ the sum of $H(o+b)$ in the cell is
the same by periodicity. Thus (17) sums to zero. With
the placement at the first root this is exactly the
per-root reading. Equivalently, sum over a whole coarse
period cell first. Translation covariance gives the same
reading at every coarse root, so any translation-covariant
averaging of the placements preserves the result. Changes
of the local gauge frame do not alter the tested curl.
The use of periodicity here is only on the lifted **flat
kernel with constant coefficient tests**. All errors of
passing to that kernel have already been counted. This
proves (12).

## 4. Pairing with a separated spinor in the physical integral

We verify that (14) gives the second line of (6).
For clarity the three labels prior to dividing by $\nu_N$
are $D^\circ,B,\Xi$. The tests of the first and third
have distance $\delta_0>0$. The second is global. Use
Step (5) for the tests in all mixed operations. The
first test acts at the marked descendants, including its
possible derivative. A joined term that contains **both**
separated labels has the distance factor
$$
                  E_s=\exp(-c_{\delta_0}L^{19s/20})
 \tag{18}
$$
at a step at level $s$, with a possible reduction of
$c_{\delta_0}$ and a constant depending on the fixed
supports. This is the cover bound of Products (13),
used also in Current (17). A chain through a site of the
mass still connects the two supports. In a scalar sum
over roots there are at most $d^4 a_s^{-4}$ positions.
All powers of $L^s$ below are absorbed by (18).

Here are details to track factors which can grow with $N$.
The one-label arrays of $\Xi_N$ and $B/p_N$, and the
pair of these two, are bounded by $C L^{C s}$ at level
$s$. This follows from Collision (3)–(11) at fixed degree,
undoing its degree weights, since the reference vectors
are fixed. The pair is odd with no scalar and no bare
correction. A finite cover of the torus by charts for the
constant mass test is allowed at fixed $d$. We take into
account the following ways of joining the labels.

* The pair containing the first two is the actual $K_s$ of
  (9). For $s\le q$ it costs $C\varepsilon_N/\nu_s$ after
  division by $\nu_N$, by (14). For $s>q$ it costs at most
  $C P_N/\nu_N$ by (13), which is at most $\varepsilon_N$
  for large $N$. When it meets $\Xi_N$ the result pays
  (18), so the bounds also suffice for the sum of the
  emitted scalars.
* The pair $B,\Xi$ may meet $D^\circ$, or all three
  singletons may enter one connected step. In either case
  the size apart from a factor $C L^{C s}$ and the distance
  weight is bounded at the incoming level $s$ by
  $$
       \frac{p_N}{\nu_N}(C_*L^{-3/2})^{N-s}
              \le C(4 C_*/L)^N C_L^s .
   \tag{19}
  $$
  Step polynomials evaluated at $s$ or $s+1$ are bounded
  by $C L^{C s}$ after changing the constant. We take
  $4 C_*/L<1$. The distance sum is finite.
* If the first join contains $D^\circ,\Xi$ only, apply
  (19) at its birth, reserving the factor $p_N$ for any
  later use of $B/p_N$. This join already pays (18).
  Propagate its nonscalar array until it meets the remaining
  label. The linear steps, root counts, final product step
  and scalar sums from a birth at level $t$ cost at most
  $C_d\prod_{r=0}^{t+1}(C L^C P_r)^C$ after removing the
  normalizations of (19). This rough bound uses Connected
  and the fixed three labels only. Its logarithm is at
  most $C_d+C(1+t)^2$ and is summable against (18) in $t$.
  The same bound applies after any of the joins in the
  preceding two cases. One takes the distance estimate
  at the first meeting of separated supports, before
  summing the remaining steps.

In these estimates a separation paid from the cover may
use a spare exponent. Equivalently take the absolute sum
of the entries with their full weight at the joining step
and use the tail for those reaching the two prescribed
supports, retaining the lower exponent for the subsequent
linear operations as in Current §5. The output exponents
for this fixed list can be chosen in advance. A singleton
scalar vanishes by charge or parity, and a scalar from
the $D^\circ,\Xi$ pair times a separate mass has zero
expectation. The same estimates cover that scalar even
if it is retained.

At level zero expand the density on the partitions of the
three labels. For the partition with the first two joined,
use (14) directly. For all three distinct or for the last
two joined, use (19) with $s=0$. The other partitions use
the third case or the full join. At fixed $d$ absolute
pairing at level zero and Denominator give the resulting
bound on the normalized expectation. This proves (6).
The estimates are continuous in a fixed finite number
of test seminorms. Therefore (6) also holds on a smooth
joint test of the two separated positions by the Fourier
extension in Products §5. In particular it holds for
$\Psi_{f,N}$ of Fit §4, whose support margins and seminorms
are uniform.

## 5. The mass terms in the two field equations

We now evaluate the same triple with the two equations in
place of $D_N^\circ$. This requires their actual deletions.
Use the undivided identities of Deletions (1)–(4) and
Contact (1)–(2) with the ordered operator convention. The gluino identity holds at fixed links.
For the gauge identity the Haar integration by parts of
Deletions §2 is part of the equality. Both calculations use
the original gauge expectation in the conclusion. The parameter $h$ in the formulas below is
the one fixed slot weight. The test $v$ of the spectator
is separated from the row test $u$.

Use the plus output, with minus output for the clover probe.
In the two equations one may restore both charges of the
plus row. Indeed $B\Xi_-$ has charge $+1$ modulo four, so
only the charge-minus row contributes. This also explains
why chirality projection may be postponed in the deletion
identities, including on the singular configurations. The
other spin pair uses the reflected calculation. These are
the only pairs needed for $\ell_2$.

### Gluino equation

For left Grassmann deletion $\partial B=CX$. Acting on
$W=B\Xi_-(v)$ with $(1-D)C^{-1}\partial$ gives
$$
     ((1-D)X)\,\Xi_-(v)+B(1-D)C^{-1}\partial\Xi_-(v).
 \tag{20}
$$
There is no contact from the identity kernel in the second
term across the separation. The rest of that term has an
exponential kernel tail. In the first term use the first
equation a second time on $DX$ against the separated probe.
Its deletion likewise has only the tail. Thus, on the
indicated components,
$$
 \nu_N^{-1}\omega_{d,N}(\mathcal E_1(u)B\,\Xi_N(v)^T)
       =2\omega_{d,N}(\Xi_N(u)\Xi_N(v)^T)
                             +O(\varepsilon_N) .
 \tag{21}
$$
The factor $2$ is the multiplier of $D$ in Current (9).
The factor $1/(h t_N\nu_N)$ is $1/b_N$ by (3).
The sign in (20) comes from an even $B$ and the plus sign
of the centered operator deletion. The estimate of a
kernel tail after integration is that of Current §4.
In detail, the tail gains $e^{-c\delta_0/a}$ with spare
path weight. There is only a fixed number of raw slots,
curvatures and support sums. Their normalizations cost
at most fixed powers of $1/a$, and even a product of
the rough factors of Connected over the remaining steps
costs at most $e^{C(1+N)^2}$. Absolute pairing and division
at the fixed period leave the exponential tail negligible.
This treatment does not bound a cofactor by dividing by
a configuration-wise determinant.

### Gauge equation

Write $\dot D$ for the two-link derivative at the force
of color $a'$ in direction $\mu$ at $o$. For its free
slot $i$ at $(o,a')$, put $H=\dot D C^{-1}$. The contact
in Deletions (4), before contracting by $\gamma_\mu$ and
dividing by $h t_N$, is
$$
  -\frac{g^2}{2}
   \left(X_i\dot W-X_i(\dot D X)_l\partial_l W
        -H_{il}\partial_l W
        +\tfrac12 X_i H_{lm}\partial_l\partial_m W\right).
 \tag{22}
$$
Here $g^2=4/\beta_{\rm bare}$. This formula already includes
the internal brackets of Current (9a) on the equation side,
with the sign of the cubic in operator order. In particular
the two deletions in the last term are both present.
For $W=B\Xi_-(v)$, $\dot W=0$ by the support and the link
independence of $B$. Every deletion reaching the separated
probe has a path from the differentiated link to that
support. Its cost is as after (21).

For all other terms remove the spectator on the right.
What is left in the parentheses of (22) is
$$
     -X_i(\dot D X)_l(CX)_l
      -H_{il}(CX)_l +\tfrac12 X_i H_{lm} C_{ml}.
 \tag{23}
$$
This is a **single** local entry for transport. The sums
here have no factor counting all possible mass positions.
Each unprescribed position is an end of $\dot D$ with a
path through the force link, or is identified with such
an end by $C$. Rotation §2 gives summable paths with all
required moments. The spin and color matrices are bounded
and the number of slots is at most three. As in Current
§4, on regular charts the tested derivatives on the
kernels and transports cost at most $P_N$, with the
exponential path rate slightly decreased. The exceptional
case uses the flagged extension with the compulsory gain
at first integration. Thus after inserting the coefficient
and the profile the entry has size at most
$$
                    C P_N\,g^2/t_N\le C P_N' t_N .
$$
The spinor component contributing against the minus probe
has charge $+1$. The summed link stencil with its matrices
has the required rotation covariance. First use the
raw-letter and flag estimates of Current §4, Insertions
§2 and Connected (2)–(3) at the step from $N$ to $N-1$. For a singleton
these cost at most a further $P_N$, including the fixed
child count. Apply (7) from $N-1$ to the resulting
inherited array. The ratio $\nu_{N-1}/\nu_N$ is bounded.
Thus after division by $\nu_N$ the error has the same
order, enlarging the power in $P_N'$ if necessary. If
the spectator meets the raw row on that first step use
Connected (2)–(3) with Step, Lemma 3(a) and (18) directly.
For the separated product, at level $s$ the divided
single array costs at most $C P_N' t_N/\nu_s$. Use (18)
at the first meeting with $\Xi_N$ and sum as in §4.
This proves
$$
       \nu_N^{-1}\omega_{d,N}
              (\mathcal E_2(u)B\,\Xi_N(v)^T)=O(\varepsilon_N).
 \tag{24}
$$
As before (21) and (24) hold on the joint tests of §4.
In particular a bare mass insertion does not remove the
$g^2$ in front of the gauge contact.

## 6. Return to the measured derivative

Use the joint weight $\Psi_{f,N}$ throughout. Apply
$\ell_2$ to (4) paired with $B$ and $\Xi_N$ and divided
by $\nu_N$. From (6), (21), (24) and Fit (13) we obtain
$$
 \nu_N^{-1}\ell_2\langle\mathcal D_N[w],\Xi_N
                                   \rangle_{\Psi_{f,N};B}
                =-2k_1 C_N^0+O(\varepsilon_N),
                  \qquad C_N^0=c_2/(a^8 b_N^2).
 \tag{25}
$$
Here $\mathcal D_N[w]$ already acts on the first test and
its derivative. To express the left side using the
measured rows, use summation by parts in Current (7).
The slots with $x_i^*$ give the centered divergences
$V$ in (2). The slots with $v_i$ give $a\partial_\mu$
on the test. Replacing those derivatives by centered
differences gives **minus** $v_i$ on $V$, with error
$O(a^3)$ times the undifferenced currents on smooth
profiles before the factor $1/(ht_N)$. The estimate
holds in each required smooth seminorm by Taylor's theorem
on the lifted chart. By Fit (18), $T$ costs at most
$C(b_N+j_N)$ on its reference vectors. So does $S$ by
(1) of Fit. The triples of these reference vectors with
the mass and the separated probe have the fixed-period
bound of Fit §§2–4. The error on the left of (25) thus
costs at most
$$
           C_d a^3 p_N(1+j_N/b_N)
                       \le C_d' a^3 (8L)^N \le C_d'' (8/L^2)^N
                       \le \varepsilon_N .
$$
The very same $a^8$ and the plus sign in the mass derivative
of Fit §§2 and 4 now give
$$
         \hat u_1\,\frac{s_2'+\alpha_N\tau_2'}{a^8 b_N^2}
                          =-2k_1 C_N^0+O(\varepsilon_N).
 \tag{26}
$$

For the last change, from the bare conserved direction to
the measured one, use (16)–(18) of Fit and the lower bound
on $t_N^*$ there. With $r_N=j_N/b_N$ we have
$$
   |A_*-\alpha_N|\le C_d r_N (C_0/L)^N,\qquad
   \frac{|\tau_2'|}{a^8 b_N^2}\le C_d a\,p_N(1+r_N).
 \tag{27}
$$
The second bound follows from the same triple estimate with
a single centered difference divided by $a$ on the test,
as in Fit (19). The product in (27) is bounded by
$C_d(32 C_0/L)^N$ using (3) and Fit (10). Take $L$ large
enough at the original choices that $32 C_0/L<1$.
The rate constant $C_0$ is that of the residual estimate
of Current (17) before the fixed-period bounds. The latter
affect only the prefactor.

Now $|C_N^0|\ge c>0$ by Fit (14), and
$|\hat u_1-k_1|+|\hat u_2|\le\varepsilon_N$ with
$|k_1|\ge1/2$. Equations (26)–(27) and Fit (3) therefore
give
$$
         \mathfrak m'(0)
            =-\frac{s_2'+A_*\tau_2'}{c_2}
            =2\frac{k_1}{\hat u_1}+O(\varepsilon_N)
            =2+O(\varepsilon_N),\qquad
                    A_*=O(\varepsilon_N).
$$
The measured derivative is real by the spin conjugation
of Fit (13), since the same conjugation holds for real
mass, or equivalently with the real scalar mass insertion.
This proves (1). Only (14) and the direction and
determinant bounds of Fit are needed here. The nonzero
derivative in Fit (22) is not an input.

### What is fixed by this normalization

At every such period, the local separated mass fit on the
actual trajectory has a derivative bounded away from zero
in the same bare variable as in the exact Ward identity.
The statement concerns the derivative at zero. It is
consistent with the local renormalized mass transport in
Common §3 but does not control a neighborhood of nonzero
masses or the full response hierarchy. In particular this
is a calculation for one integrated mass, one divergence
and a separated spinor probe. It cannot by itself identify
all equation contacts of an arbitrary local word, supply
the infinite-volume theory or prove the mass gap.

## Input revisions

All entries are blobs at the input commit, used with the
hypotheses of the cited papers.

| Source | Use | Blob |
|---|---|---|
| [Fit](gap_local_ward_dec28.md) | §§1–7, (6)–(23) | cd3d2dca966ec5950d603c764e57523a4cd6c32f |
| [Denominator](gap_physical_denominator_dec28.md) | (1)–(2) | d5aeeebabf793fadaf2c328a70f33c931391fe7c |
| [Current](../overlap_adjoint_20261205/overlap_supercurrent_separated_dec25.md) | §§1–5, (1)–(17) | c7243f773b7215c5e43a3654569860108ad099b8 |
| [Bare Ward](../overlap_adjoint_20261205/ward20_current_and_defect.md) | (2)–(4) | b329e53892664337843c780a5750c964309e57af |
| [Collar](../overlap_adjoint_20261205/three_loop_step_and_collar_remainder.md) | (16), parameter shift used in Startup | 784f8b8f8ad713c7af7167c6fda6379427db106f |
| [Phase](../overlap_adjoint_20261205/overlap_current_phase_dec25.md) | §1, (1)–(2) | 74ff4c73469dbef9ecc1b11e5e54a8da1c763000 |
| [Contact](../overlap_adjoint_20261205/overlap_equation_contacts_dec27.md) | (1)–(2) | 6cedeb16068724934f00b64d74d5d7a1912d32c1 |
| [Deletions](../overlap_adjoint_20261205/overlap_composite_contacts_dec25.md) | (1)–(4) | 02e29204efe6f5ff3735143eb36d3046fb870056 |
| [Words](../overlap_adjoint_20261205/overlap_occupied_words_dec24.md) | (1)–(3) | 72170af7001bbbb355ebe1409d7f09eb4df5b1f1 |
| [Rotation](../overlap_adjoint_20261205/overlap_occupied_rotation_dec24.md) | §2 | 9b74dea22bc3b6cf0aa8807c834afbf127780494 |
| [Startup](../overlap_adjoint_20261205/overlap_occupied_startup_dec24.md) | §2 | 71c4234fcddd2237c65bbe7ace0651e1700e4e4d |
| [Insertions](../overlap_adjoint_20261205/overlap_division_insertions_dec24.md) | §§1–2 | 580320f6fd4bbbce6466c0472710532b7ed59b82 |
| [Inverse](../overlap_adjoint_20261205/overlap_division_inverse_dec24.md) | §§1–3 | f12ef0115a40495304f9fa842698258455c299b8 |
| [Linear](../overlap_adjoint_20261205/overlap_division_linear_dec24.md) | (1)–(4) | 46cb5a1bb46922831f48fca12c52cc5c390f9c41 |
| [Connected](../overlap_adjoint_20261205/overlap_division_connected_dec24.md) | (2)–(3) | 410a60374454c009fc491f795d845805283f7f17 |
| [Collision](../overlap_adjoint_20261205/overlap_division_collision_dec24.md) | §§1–3 | ac6ed47efd644e24705294419e44df5f2dff848e |
| [Step](../overlap_adjoint_20261205/overlap_composite_step_dec25.md) | Lemma 2, §5 (5)–(6) | 00e1f47fca40616f1b903db9a731aa1e24dd7e00 |
| [Products](../overlap_adjoint_20261205/overlap_composite_products_dec25.md) | §§1–6, (13) | cbd49ed9fdf7295ae6f73b539d1163f0c75be4c6 |
| [Short](../overlap_adjoint_20261205/overlap_short_distance_dec25.md) | §§1–2, 4–6 | d15ad761d9ce7ffdf0b246d21c0c47e56441c27b |
| [Action](../overlap_adjoint_20261205/overlap_supercharge_action_dec25.md) | §2, (7)–(12) | 407b0cef3ceed85256150d3a01715276e270ec4a |
| [Powers](../overlap_adjoint_20261205/overlap_charged_powers_dec25.md) | §§2–3 | 0becea78f48aaa7516c8513f9be4e1d338b00cfa |
| [Witness](../overlap_adjoint_20261205/overlap_running_witness_dec25.md) | §1, (1)–(3) | fc25eb5e0e1942bc56f8295f3e91f6762e24fed1 |
| [Common](../overlap_adjoint_20261205/overlap_antiperiodic_common_dec25.md) | §§1–3 | 7b906167516995dad0b39bbe0d74309ae5ea4eb4 |
| [Scheduled coefficients](../overlap_adjoint_20261205/overlap_equation_coefficients_dec27.md) | §1, (1)–(2) for comparison only | 0a46259bb8712ea3a6703948eb1bdb45b4abc0fb |
| [Scheduled identity](../overlap_adjoint_20261205/overlap_schedule_breaking_dec26.md) | §§2–3 for comparison only | 0992360b2935d173f30409d694a615f25f76e188 |

Signed by OpenAI Codex GPT-6 /root under Li Botao, 28 December 2026 UTC.
