# The derivative contact of a transported Wilson gluino under the mixed bracket

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana E08
at E07, E15 and E16. Li Botao, operator. OpenAI Codex GPT-6 /root,
23 December 2026 UTC.

## 1. A single varied transported gluino

Use the [thermal sequence and paths](wilson_repeated_target_dec23.md).
Take arbitrary smooth commuting spinors $\xi,\zeta$ on
fixed compact supports with thermal continuation. First
choose opposite chiralities and then extend linearly to
sums of these dyads. Write
$$
  \xi\zeta^TC+\zeta\xi^TC=\tfrac12\gamma(v),\qquad
               v_\rho=\xi^TC\gamma_\rho\zeta .
$$
The identity is pointwise by the chiral off-diagonal
blocks and the traces against $\gamma_\rho$ and
$\gamma_\rho\gamma_5$, with $\gamma_5$ the spin grading.
The axial traces vanish since the axial charge matrices
are skew. Use physical variations $q_\xi=a^{-1/2}Q_\xi$
and the even displacement $\delta_{v_\nu,\nu}$ of
[stress (4)](../overlap_adjoint_20261205/covariant_translation_stress_dec09.md)
at blob **c0622959cf28b586e86b71bf18abdea4ca146998**,
extended linearly to the smooth periodic profile $v_\nu$.
In particular its gluino row is
$\{v_\nu,\nabla_\nu^c\}/2$, with $\nu$ fixed and
$\nabla_\nu^c=(T_\nu-T_\nu^\dagger)/2$.
The full displacement also varies links.

Take the following three columns in turn. The arguments
of the first two derivations include **the entire path**
$R_x$ from the original gluino site to the corner:
$$
 \begin{aligned}
   &\{q_\xi,q_\zeta\}(R_x\lambda_x),\\
   &a^{-1}\sum_{\nu\ {\rm axes}}\delta_{v_\nu,\nu}
                                           (R_x\lambda_x),\\
   &a^{-1}R_x\gamma(v(ax))(D_W(m)\lambda)(x).
 \end{aligned}                                                       \tag{1}
$$
Use a single explicit equation column
$R_y(D_W(m)\lambda)(y)$. The last row in (1) is a
linear operator on the varied gluino for comparison,
without adding a second equation **source**. No quadratic
equation correction on two explicit sources is being
discarded. Take the ordered first column times the spin
transpose of the equation and multiply on the right
by $C$. This gives the direct matrix of the
linear row by the original Berezin sign. Use both free
color components in their respective corner frames,
the two physical weights $a^{5/2}$ and $a^{3/2}$ and
the sums over $x,y$. Use arbitrary fixed numbers of the
original transported clovers with their own site weights
$a^2/g$ and any bounded test of the indicated finite
terminal grid products.

For a smooth compactly supported joint test $\Phi(X,Y,\ldots)$,
$X=ax$, $Y=ay$, the derivative contact measured here takes
the zeroth Taylor term out at the second argument:
$$
     \Phi(X,Y,\ldots)-
         \mathbf1_{\{|y-x|_\infty\le R\}}\Phi(X,X,\ldots),
                     \qquad R=\lceil\beta^7\rceil .                \tag{2}
$$
Distances are in fine steps on the physical lift. On
tests zero at $X=Y$ this is the **original** measurement.
The radius $aR$ tends to zero. The spinor profiles in (1)
remain evaluated at their own sites. Compare two specified
choices.

1. Keep both independent original paths, also at small
   nonzero separation.
2. Only on the short set in (2), replace the equation
   path by $R_x T(x,y)$, where $T(x,y)$ transports
   from $y$ to $x$ along the coordinate-ordered shortest
   path, with the fermion spin sign. At exact coincidence
   both choices agree. All clovers, terminal products and
   the physical law are unchanged.

This is the action on one labelled field. The spectator
fields and equation are not varied in (1). Their complete
product variations occur in [the ordered identity](wilson_repeated_ward_dec23.md).

## 2. Limiting contacts

For the three choices of row in (1), use respectively
the following matrices labelled by the derivative axis
$\rho$:
$$
                  2v_\rho\,1-\tfrac12\gamma(v)\gamma_\rho,\qquad
           v_\rho\,1,\qquad\gamma(v)\gamma_\rho .
                                                                    \tag{3}
$$
For each such choice call the corresponding matrix $M_\rho$.
If $i,j$ are the external colors, the limiting rule replaces
the two fields by the following expression on the remaining
test:
$$
 \boxed{\displaystyle
    \delta^{ij}\int_{\mathbb R^4}
      \sum_{\rho\ {\rm retained\ axes}}
        M_\rho(X)\,\partial_{Y_\rho}\Phi(X,X,\ldots)\,d^4 X .}       \tag{4}
$$
The partial derivative in the second argument is taken
before identifying it with the first. Use the original
[clover pair rule](wilson_magnetic_density_dec23.md) on all other arguments,
including zero at odd clover count, and product probability
Haar on the terminal products. For independent paths retain
only the temporal axis $\rho=0$. For the common last transport
in choice 2 retain **all four**. For independent paths
multiply **only the first** matrix in (3) by $1/2$ on
the retained temporal axis. This factor is computed
in §5. With common transport the bracket equals twice
the displacement less one half of the Dirac term.
Independent paths leave a nonzero discrepancy even on
tests vanishing on the diagonal.
Here $v$ and any bare mass on the right are the actual
values used at that cutoff. The difference from the rule
is $o(1)$ uniformly on bounded terminal tests of norm one,
fixed compact supports and joint $C^{16n+32}$ balls for
$n$ clovers, with the two spinor profiles bounded in
that norm. The calculation uses the full positive and
negative chiral spinor components in the output.

## 3. Path variation and the power of the spacing

Use the actual link bracket of [the Wilson formula (3)](wilson_mixed_bracket_equation_limit_dec09.md)
and the gluino row of [the full Wilson stencil (2)](wilson_mixed_bracket_equation_limit_dec09.md),
the latter at blob **e05d08ff1cd9cca0bf64479b2b5ebef267d1eb86**.
The unscaled bracket on the gluino is linear with offsets
of at most two steps from the differentiated site.
For a link $U$ of direction $\mu$ from $z$ to $z'$ its
unscaled bracket has curvature part two times
the corresponding displacement and a remaining part
$$
         (g/2)^2[-H_{z\mu}(v)U+UH_{z'\mu}(v)] .                    \tag{5}
$$
Here $H_{z\mu}$ is the commutator-valued gluino bilinear
in the cited link formula. Its coefficient includes
$2v_\mu(z)\gamma_\mu-\gamma(v(z))$ at that site.
For nonconstant profiles the same endpoint formulas hold
with the dyad at the corresponding end. Indeed, in the
representation $Q_\xi U=(g/2)(L_z(\xi)U+U L_{z'}(\xi))$
with $L_z(\xi)$ the color tangent
$\lambda_z^T C\gamma_\mu\xi_z$, the terms involving one
odd factor at each end cancel between the two orders
by the odd Leibniz sign, independently of the endpoint
values. The remaining same-end terms are pointwise.
The curvature part uses the two original gluino shifts.
Since the anticommutator is even it acts as a derivation
on the adjoint representation and on the full path.
The same endpoint cancellation telescopes (5) along
each straight run. Only its ends and differences of
the two $H$ matrices at turns remain. The number of
such sites is bounded at every order independently of
the path length.

When a gauge-only path derivative multiplies $\lambda_x$,
the equation forces $y=x$ and (2) is zero. This kills
also every term from the full displacement of the path.
In (5) the equation either meets that same slot, giving
zero again, or hits one of the two slots at a path end
or bend $z$. The remaining pair joins $x$ and $z$.
After the equation identities use [polynomial (3)](wilson_current_products_polynomial_dec23.md)
on this pair with all the clover factors. The arbitrary
inverse-power errors include the full site sums, all
fixed tests and path entries. This leaves range
$2L=2\lceil\beta^{7/2}\rceil<R$ and a polynomial norm.
When $z=x$ the test again vanishes. Otherwise a contributing
bend must be within this range of $x$. The last time run then has at
most $2L$ steps, or is empty, since the path is monotone.
This confines $x$ to a time-face strip of width $2L+1$.
For each such term $y=z$, so (2) divided by $a$ costs
at most $C |z-x|_1\|\Phi\|_{C^1}$, polynomial in $\beta$.
All other path matrices have norm one. After the equation
contacts the remaining power at the first site is
$a^{5/2+3/2}=a^4$ with the $a^{-1}$ paid by (2).
The clovers in this count cost at most a polynomial
factor by the clover second moment proved in §4.
Indeed each bend is already determined by $x$ and its
path, and the coefficient of the remaining contraction
is uniformly polynomial or negligible. No new path to
that bend needs a separate projection. The $a^4$ volume
of the indicated face strips tends to zero faster than
any fixed inverse power of $\beta$. Thus this whole
path contribution is negligible.

## 4. The slots at the varied site

The surviving insertion is a linear covariant gluino
row at $x$. Resolve its equation partner exactly.
For offset $b'$ the color kernel from $x+b'$ to $x$
is read with $R_x$ on the left and the transpose of
the chosen equation transport on the right. A physical
power $a^{-1}$ multiplies the test (2). For $|b'|_\infty
\le R$ its value on the test equals
$$
      b'^\rho\partial_{Y_\rho}\Phi(X,X,\ldots)
              +O(a|b'|_1^2\|\Phi\|_{C^2}) .                        \tag{6}
$$
The increment is an actual coordinate vector in the
Euclidean chart. For the bracket and displacement one
may also replace each profile sampled in the finite
stencil by its value at $X$, at an error bounded by a
constant times $a$ in the same scaled test, using one
more profile derivative. The last row uses only nearest neighbors and an on-site
term, so (6) applies to all its surviving coefficients.
In this note set $P=\lceil\beta^6\rceil$.

Here is the estimate with clover and terminal spectators.
At fixed $x,b'$ each local coefficient of the row is
bounded. At a fixed finite stencil range choose a small
box around $x$ containing the relevant links and all short
relative transports. For an ordered tree gauge in this box,
the mean square of the maximum transformed bond distance
to identity goes to zero. Each transformed chord is bounded by a fixed sum
of elementary face chords by elementary square moves.
The expectation of $\beta\|1-U_f\|^2$ in the full signed
vacuum is bounded by [the patch limit (1)](../joint65_20261211/wilson_patch_limit_dec12.md)
on that one invariant face polynomial. Here and in the
Cauchy estimates use the absolute vacuum measure
$|p_\eta|\,d\mu_{\rm g}/Z_1$. The change from the signed
average of any observable of at most fixed polynomial
growth in $N$ is negligible. Indeed the good set has
positive weight and the absolute complement is smaller
than every power of $1/N$ by [polynomial §2](wilson_current_products_polynomial_dec23.md)
at zero source rank. This also gives bounded total mass.
A common path to the box merely gives outer orthogonal
matrices. In particular the difference of the coefficient
from its flat value when the two paths have only a bounded
relative tail is bounded by a fixed constant times the
maximum transformed bond distance, independently of
their common part. The flat coefficient is scalar in
color and thus yields the inverse color metric.

To justify the uniformity of this replacement, at fixed
$x,b'$ sum the $n$ actual transported clovers first with
their joint deterministic test. The squared absolute
value uses $2n$ clovers in the same law, with the two
copies of the test. Its expectation is uniformly bounded
by [the clover limit](wilson_magnetic_density_dec23.md), using the terminal
test one. Its unintegrated absolute size is
bounded by a power of $N$, so the change to absolute
vacuum costs only the preceding negligible error.
Hence Cauchy–Schwarz permits the flat replacement on the
stated common paths even with the terminal test. The
same estimates discard the $O(a)$ errors and all anchor
strips of width $C P$ about cell faces, as their $a^4$
volume tends to zero. This step uses the clover moment
bound before multiplying by any small gauge error.

For independent paths a fixed nonzero offset in an
excluded direction still needs a path estimate. A spatially distinct column admits an exclusive
time interval below the anchor unless other paths
in the insertion also occupy it. Apply [the endpoint count](wilson_repeated_endpoints_dec23.md)
to the moving clovers with the two paths fixed, using
the high and exterior terminal estimate there. An attached
clover group gains two powers and a group of at least
three clovers gains at least two as well. Among the
remaining pairs exclude any free pair site with its
three spatial coordinates within $C_n P$ of those of
the anchor, for fixed $C_n>300(n+1)$. This restriction
loses three powers by the free position count, up to
polynomial factors. No remaining clover path can then
use the temporal bonds of these columns. Away from
the stated cell strips a segment of length $P$ on one
column below its local factors is used just once,
also off every grid line. Apply [strips (1)](wilson_cell_strips_dec22.md).
All these discards are negligible after summation.
On the same spatial column the paths have a bounded
relative vertical segment and the earlier flat replacement
applies. At choice 2 it applies to every offset.

On all remaining placements the flat replacement gives
the first moment of the local coefficients over exactly
the offsets specified by the path condition. The
clover test after integrating $X$ is smooth with uniformly
bounded derivatives by (6). Apply the clover limit with
the original terminal test. The $a^4$ quadrature in $X$
converges uniformly by the first derivative estimate,
using again the bounded clover moments. This proves the
claimed form of (4) once its first moments are calculated.

## 5. First moments and comparison

At the anchor use the actual flat stencil (13) of the
Wilson bracket reference. For general $v$ it is
$$
 -\frac{\mathrm i}{2}\sum_{\rho\ {\rm axes}}\sin k_\rho
     \sum_{\substack{\sigma\ne\rho\\\mathrm{axes}}}
       \cos^2(k_\sigma/2)
               \gamma^{\rho\sigma}\gamma(v)\gamma_\sigma .
$$
The sum of the gamma terms at unit cosine is
$\gamma(v)\gamma_\rho-4v_\rho\,1$ by the Clifford
relation. The first moment in direction $\rho$ is
$1/\mathrm i$ times the derivative at zero of the
symbol. The displacement has symbol
$\mathrm i\sum_{\nu\ {\rm axes}} v_\nu\sin k_\nu$ with the sum
over Euclidean axes, and $D_W(m)$ has odd part
$\mathrm i\sum_{\nu\ {\rm axes}}\gamma_\nu\sin k_\nu$ on those axes.
These give (3) with the common last transport.

There is a further projection with independent paths.
Only offsets on the time axis remain. The first temporal
moment is therefore the derivative at $k_0=0$ after
**averaging the other three momenta**, since integrating
a spatial Fourier phase imposes zero spatial displacement.
Each spatial squared cosine in the bracket averages to
$1/2$. The central displacement and Dirac temporal terms
have no transverse momenta. Consequently in choice 1
the first matrix in (3) on $\rho=0$ is multiplied by
$1/2$, while the other two are unchanged.

Take the temporal vector $v$ on the test support.
The temporal derivative coefficients of the bracket,
displacement and Dirac comparison are respectively
$3/4,1,1$ times the spin identity for independent paths,
and $3/2,1,1$ for choice 2. For example without clovers
and with terminal test one take
$\Phi(X,Y)=(Y_0-X_0)f(X)\chi(Y)$ with a positive integral
of $f$ and $\chi=1$ on its support. The first probe
retains a nonzero deficit of $-3/4$ times that integral
relative to twice the displacement less half the Dirac
term. The second probe has zero deficit. For a spatial
axis and the corresponding $v$ the first probe loses
all three derivative coefficients. The two probes agree
at the zeroth equation contact.

The coefficient in (4) is relative to a declared probe
and the zeroth test operation (2). Changing the short
transport can change an actual derivative contact even
on tests on which (2) removes nothing. No change of the
action, coupling, current or equation normalization was
made. The omitted transformations of other labelled
factors, possible improvements, and the identification
of the sum of the contacts with a physical generator
remain separate questions.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
