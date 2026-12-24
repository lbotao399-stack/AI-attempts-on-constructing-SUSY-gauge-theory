# Scalar response, the actual clipped coupling and reentry of the array

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C16–C18. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [wave](overlap_occupied_wave_dec24.md) through
**726182a0a7d00a78b51f2cb54f62abd434dc9d63** with all
its hypotheses, and [November (7.4), (15.7)–(15.10),
(120.1)–(120.8)](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02).
We work with a **positive logarithm of the correction**
in the density.

## 1. Statement of the step

For the prescribed stationary history, take all fixed
support reserves first, then the large power of three
$L$, the large letter weight $h$, the lower threshold
on $x$ and the eligible sides as in components §1.
Use $n_0$ as in wave §1. Start the step from the
actual density of integrand §1. The input regular
and exceptional arrays have norms at most $16w(x)$
at the fine arguments, with the short zeros and
covariances specified in wave §1. The input inverse
coupling $\beta$ is in components (1).
With $U$ the output, the exact integral has form
$$
        e^{u_s-S_s(U;\beta')}
                E_H(e^{R_s}\mathcal P_s)\,v_s
$$
where the auxiliary variables and Haar and block
normalizations are as in startup and integrand.
The output logarithm $R_s$ uses the regular
coefficients $E'$; $\mathcal P_s$ uses the
exceptional coefficients $K'$ with their full
coverage conditions. They have the same covariance
and short zeros, at scale $x$, and
$$
 \begin{aligned}
 \beta'&=\beta+u_{g,s}+u_{f,s}-\Delta,\qquad
          |\Delta|\le D(x)=C_{L,h}/S_x,\\
 \|E'\|_x&\le w(x)/1000,\qquad
 \|K'\|_x\le C_L e^{-c_L S_y^2}\le w(x)/1000,\\
 h^2|z|&\le C w(x)/L,\qquad
 |u_s-u_{s+1}|\le C_{L,h}(1+\log y)n_s^4,\\
             W_{q_f}(E')&=0,\qquad G_{q_g}(E')=0 .                  \tag{1}
 \end{aligned}
$$
The gauge test $G$ is defined in §3 below.
The outgoing norm has exponent one, derivatives
through six on the regular domain and value on
assigned exceptional sets. The positive constants
in the exponential estimate can be decreased
or increased at fixed $L,h$ as in components.
All the maps are real on physical inputs and
holomorphic on admissible complex lines with
fixed predicates. No convergence assumption on
$u_s$ is made in these statements.

## 2. Removing the short constants and affine response

Use the regular array after wave §3 and put
$\beta_*=\beta+u_{g,s}+u_{f,s}$. Call the unit
classical action $S_{\rm cl}$, with the actual
direct clipping, selected squared row and both
masked classical corrections. Thus the change of
$S_s$ per unit of $\beta_*$ is $S_{\rm cl}$; the
loop row stays fixed. Denote the regular norm at
a large fixed exponent $A$ by $\alpha$. By wave
(6) and its final redistribution,
$\alpha\le C_A w(x)/L$. Only the scalar entries
will change in this note.

For each short scalar label $i$ with support $X_i$,
function $f_i$ and good indicator $\chi_i$, put
$c_i=f_i(1)$. Use
$$
       \chi_i f_i=c_i+\chi_i(f_i-c_i)-(1-\chi_i)c_i .
$$
The first term goes into $u_s$, costing at most
$n_s^4\alpha$ in sum. The last attaches to a flag
on $X_i$. Use the clover $\mathcal C_{\mu\nu}(o)$
of (15.8) with its actual based orientations,
$$
 \mathcal C_{\mu\nu}(o)=\tfrac14
       \sum_{\substack{\epsilon,\epsilon'\in\{-1,1\}\\
                       \mathrm{signed\ plaquettes}}}
       \epsilon\epsilon'\, k(U_{\epsilon\mu,\epsilon'\nu}(o)).
$$
Here $k$ is the gauge-algebra projection in §7.3.
By lifts §3 the Hessian factors through the
pair of constant curls, with bilinear form $B_i$.
The weighted anchored sum of $\|B_i\|$ is at most
$C(t')^{-2}\alpha$, since an affine potential
giving a unit curl, centered at the anchor and
multiplied by $t'$, fits the input directions of
that output norm. The first variation of each
clover in such an affine potential is its curl,
by the four directed elementary loops. Therefore
subtracting
$$
        \tfrac12 B_i(\mathcal C(o_i),\mathcal C(o_i))
$$
gives zero affine Hessian. On the original good
domain every plaquette at the root is good.
Put the difference and both link lists under a
common indicator, retaining the signed attachment
on the old domain. The norm cost of this operation
is at most $C_A\alpha$, since the tested derivatives
of each clover cost at most $C t'$ through order
six. To keep the predicate and every incidence
read use the support enlargement of (15.8).
If a previously short label becomes long it
requires no additional subtraction.

Align the removed clovers on the small common
indicator at each root with their signed
differences retained. There is one anchor per
site. By lifts §3 their sum is the common
clover square with coefficient $d_{\rm loc}$,
$$
       \tfrac12 d_{\rm loc}\sum_{\substack{o\\\mathrm{sites}}}
                     \chi_o |\mathcal C(o)|^2,\qquad
             |d_{\rm loc}|\le C(t')^{-2}\alpha .                     \tag{2}
$$
The squared norm uses the prescribed color
metric on each positive plane. Change the
extracted coupling to $\beta_*-d_{\rm loc}$.
In the regular plus exceptional exponent this
requires **subtracting** $d_{\rm loc} S_{\rm cl}$.
The positive removed clover sum in (2) must
be combined with that subtraction.

For each direct or squared-row atom take its
clover response on the cover as in the passage
from (15.9) to (15.10). At a root their sum is
the unit clover square since the direct row plus
the squared curvature row has multiplier one
at zero momentum. This includes atoms of
winding length with the indicated cover response.
Give each response its atom's path support
and clover stencil, retaining any indicator
change. Keep the difference of the response
and the unmasked atom on their common good
support multiplied by $d_{\rm loc}$.
Every short such difference vanishes at
identity and has zero affine Hessian.
Include also the negative of both unit
classical correction rows times $d_{\rm loc}$
on their path indicators. Those start at
least at third order. By the metric estimates
in Theorem 8.1 and the two higher-degree
path estimates of Theorem 9.1 the regular
cost is bounded by
$$
       C_A |d_{\rm loc}| (t')^2
                   +C_{L,A}|d_{\rm loc}| (t')^3\le C'_A\alpha .       \tag{3}
$$
For the first term the common pre-$L$ metric
rates pay the true path powers including the
six derivatives, since each differentiated
curvature still has a factor $t'$. For the
second delay the threshold after fixing $L$.
The same estimate applies to the unit
classical atoms themselves on their good
indicators with $|d_{\rm loc}|$ replaced by one.

Return the masked classical atoms to the
actual clipped action in the extracted density.
For the direct price the discrepancy on a
failed indicator is bounded by $C |d_{\rm loc}|
(t'+(t')^2)$ by the compact chord bound and
the linear price above threshold. For a
squared-row path pair include the relaxed
row tests as in (15.10), so the good
indicator implies selection. The remaining
selector discrepancy has hit at most
$C_L(1+b)^C |d_{\rm loc}|(t')^2$
since the true-length reserve absorbs both
relaxing chord bounds. These terms enter
the correction with the sign of minus the
actual price plus the masked price times
$d_{\rm loc}$. They meet output flags.
All changes of clover and constant indicators
above have hit bounded by $C_L(1+b)^C\alpha$
using exponent reserves for the old-root
count. In particular the correction has
the required smallness of components §5.

## 3. The second gauge shift

Write $E_1$ for this regular array, bounded by
$C_A\alpha$ at a fixed output exponent $A_1>1$
with the remaining reserves, where $A_1<A$.
Use $X_0=\mathrm i\sigma_3$ of screening §1,
unit for the prescribed metric. For
$q=q_g$ take
$$
  A_q(u,\mu)=\delta_{\mu 1} X_0\sin(qu_0)/q,\qquad
  G_q(E_1)=\left.\frac1{n_s^4}\frac{d^2}{dv^2}
       \sum_{\substack{i\\\mathrm{regular\ scalar\ labels}}}
                          f_{1,i}(e^{v A_q})\right|_{v=0} .          \tag{4}
$$
On real data each summand is real. This formula
continues the physical test complex linearly.
Every indicator in (4) is one on an open
neighborhood of the flat field at fixed torus.

Use $r_o(u)$ for centered coordinates of $u-o$
modulo $n_s$, with any fixed tie rule. At the
root $o$ gauge away the constant part using
the periodic site potential
$\phi_o(u)=X_0\sin(qo_0)r_o(u)_1/q$.
All color arguments commute. Off the coordinate
reset the transformed field is bounded by
$C d(o,u)$ since $\sin(qv)/q$ is Lipschitz
with constant one. On the reset the size is
at most $C n_s/q\le C n_s^2$ and
$d(o,u)\ge n_s/2-1$. Thus the direction norm
costs at most $C/t'$ even on a winding support.
For a short patch there is no reset. Subtract
the affine potential
$\delta_{\mu1}X_0\cos(qo_0)r_o(u)_0$.
The error is bounded by $Cq(1+d(o,u))^2$,
and the Hessian kills the affine pair.
The full test consequently obeys
$$
        |G_q(E_1)|\le C(t')^{-2}
              (q+e^{-A_1 m_L})\,\|E_1\|_{A_1}.                      \tag{5}
$$
For a unit of $S_{\rm cl}$ write $\kappa_q$
for its (4) reading. The quadratic form is
the base metric of stationary (1).
The only nonzero plane curl is
$2\sin(q/2)X_0\cos(q(u_0+1/2))/q$.
Its squared norm has average
$2\sin^2(q/2)/q^2\ge 2/\pi^2$
by the allowed mesh and $q<\pi$.
The uniform metric lower bound gives
$\kappa_q\ge c>0$ independent of $L$.
Set
$$
                 d_q=-G_q(E_1)/\kappa_q.
$$
Add $d_q$ to the coupling and $d_q S_{\rm cl}$
to the correction exponent. On the good
indicators use all unit atoms of §2. **Place
each short atom on a support of cover number
$m_L$**, enlarging by the neighboring-site
rule of wave §3 with the same anchor and
transformed data. Leave the long ones on their
supports. Thus the extra terms do not affect
the short Hessians. On identity germs their
sum has exactly the reading $d_q\kappa_q$.
They have no fermion slots. Use the signed
old-indicator differences and the actual
clipping discrepancies as in §2, now with
the opposite sign and coefficient $d_q$.

At exponent $A_1$ even the full enlargement
cost in the regular norm is bounded by
$$
     C_{A_1} (t')^2 |d_q| e^{A_1 m_L}
                       \le C'_{A_1}\|E_1\|_{A_1}
$$
from (3),(5) and $L\ge A_1 m_L$.
At a hit allow also $C_L(1+b)^C$ for the
larger patches and the anchors. Fix enough
reserves between $A_1$ and the final exponent
one to perform the forced mergers. Every
attachment has the required smallness even
if estimated by a fixed polynomial in $1+b$
times $|d_{\rm loc}|+|d_q|$, since
$$
      |d_{\rm loc}|+|d_q|
       \le C_{L,h}\frac{w(x)}{\tau(x)^2}
       = C_{L,h}\sqrt{x/y}\,S_x^{-1}.                               \tag{6}
$$
Components §5 therefore preserves the
exponential flag estimate. The regular norm
is bounded by $C_A w(x)/L$ with constant
fixed before $L,h$. Choosing $L$ for this
constant and delaying $x$ gives (1) with
$\Delta=d_{\rm loc}-d_q$. Both readings
are now zero, including the long terms.

## 4. The total scalar and fixed tests

Let $N_{\rm nt}$ count fine positive links left
after the axial tree, $E_s$ the coarse positive
links and $Z_{\beta\alpha}$ the single bond noise
integral at the fixed stiffness $\alpha$ of
components §2 (here distinct from an array norm).
Use $A^\flat$ for the flat cut precision of
(11.3) with inactive identity completion.
Keeping the $r=-1$ scalar moments until §2 and
the indicated short constant convention gives
$$
 \begin{aligned}
 u_s-u_{s+1}={}&-|E_s|\log Z_{\beta\alpha}
       +N_{\rm nt}\log[(2\pi/\beta)^{3/2}j(0)]
          -\tfrac12\log\det A^\flat\\
       &+\log\lambda_z(1,1)
                     +\sum_{\substack{i\\\mathrm{short\ scalar\ labels}}}c_i .
 \end{aligned}                                                       \tag{7}
$$
One can keep $r=-1$ constants on their bounded
comparison rectangles, short after $L$ is chosen
for the fixed geometric enlargements, or simply
leave any long ones in the regular array.
Pure gauge normalizations extracted earlier
instead of at §2 are counted once in (7).
Here $j$ is the probability Haar chart density
of (11.3). There are $|E_s|=4 n_s^4$ output
links and $N_{\rm nt}=(3L^4+1)n_s^4$, since
each of the $n_s^4$ trees removes $L^4-1$
links from the $4L^4$ per cell. Thus
the precision and its inverse are uniformly
bounded at fixed $L$ by Lemma 10.5.
The real bond integral is between positive
constant multiples of $(\operatorname{Re}\beta)^{-3/2}$
by the same integration as in components §2.
The complex ratio stays in the disk of radius
$1/2$ about one, so this defines a single
branch continued from the positive axis.
The Gram logarithm and the wave change have
bounded sums per site by curved transfer
and wave §2. This proves the estimate of
(7). The physical bare plaquette constant
of startup (1) is separate.

All choices of supports, orders, cut radii,
representatives of ties, stencils and tests
can be fixed before varying the input within
the stated bounds. When taking differences
of coefficients always include their common
zero-extended list of **labels**, with a
function evaluated only on its own allowed
domain. The countable sums are locally
normally convergent there in the tested
norms by the absolute bounds. The
short-jet operations, real readings continued
complex linearly, fixed-point limit in wave
§3 and the estimates for the restoration
exponentials therefore give the stated
holomorphy. This proof needs six real gauge
derivatives on regular charts. It does not
assert a complex link neighborhood of any
hard selector.

When $x-\ell$ is eligible, the next step has
fine radius and threshold exactly $b(x),\tau(x)$.
Since
$$
 \frac{w'(x)}{w(x)}=-\frac1{2(x+\ell)}-\frac1{2x}
                    +\frac{2\log\log x}{x\log x}<0
$$
after delay, (1) gives the required array input
bound $16w(x-\ell)$ there. The next coupling
band is a condition on the simultaneous trajectory.
It need not hold at an arbitrary boundary value
of the present input coupling.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
