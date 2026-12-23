# A physical pseudoscalar pair after just the individual Wick subtractions

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana D03.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use [the physical composite convention](wilson_local_products_dec23.md)
at **1f922f96d6435f9b906050c20edbad75cfece5bf**, at $m=0$.

At each site take the bilinear $\lambda^T J\lambda/2$ with
$J=C\gamma_5$ from [the axial calculation](wilson_ward_axial_projection_dec22.md).
In a real smooth test $f\ge0$ of compact support, form the physical
single insertion $O(f)$ with site weight $a$ and its **individual**
Wick subtraction using $P_L$. Thus each $\lambda^i\lambda^j$ is
replaced by $\lambda^i\lambda^j-P_L^{ij}(x,x)$ in the combined
orthonormal spin and color coordinates. Consider the product of two
of these already defined insertions without their joint counterterms.
With terminal test one,
$$
 \boxed{\displaystyle
       \liminf_{j\to\infty}
               -a^2\big\langle O(f)O(f)\big\rangle_0
                 \ \ge\ \frac{3}{32}\int_{\mathbb R^4} f(X)^2\,d^4X .}
                                                                    \tag{1}
$$
Equivalently take the real part on the left for the lower bound.

In the actual undivided coefficients first use
[polynomial (3)](wilson_current_products_polynomial_dec23.md)
and then restrict the resulting vacuum integral to its good event.
Both errors are smaller than every power of $1/N$ after all weights:
for the latter use the all-field polynomial bound there with the
empty-coefficient complement estimate. On that event one may also
use $D^{-1}C^{-1}$ instead of $P_L$ in all pairings, including
the internal subtractions, by the operator error (2) there.
Here $D=D_W(0)$. This ordering never applies a bound for
$(D^{-1})^2$ on the exceptional event.

For two skew bilinear matrices $A,B$ and a skew field contraction
$G$ the two cross-pair terms together equal
$-\operatorname{Tr}(AGBG)/2$: the two Wick signs are opposite
and switching the final two slots reverses the sign of $B$.
Internal pairs cancel against the individual subtractions.
For $A,B$ equal to $J$ supported at the respective sites $x,y$,
the cross term is
$$
    -\tfrac12\operatorname{tr}\big(
       \gamma_5 D^{-1}(x,y)\gamma_5D^{-1}(y,x)\big)
          =-\tfrac12\|D^{-1}(y,x)\|_{\rm HS}^2 .                   \tag{2}
$$
The trace is over the twelve spin and color entries and the norm
is their Hilbert–Schmidt norm. The equality uses
$\gamma_5 D\gamma_5=D^\dagger$, immediate from the signed shifts
and Clifford relations, and cyclic cancellation of the two charges.
There is no doubling of the Majorana field.

After the good-event replacements, the retained cross terms (2)
are nonnegative after the overall minus for this test. Residual
disconnected factors from the polynomial Wick terms have already
been included in the error, without assigning them a sign.
The good-event density has mass $1-o(1)$ and is nonnegative
by [the signed comparison](wilson_orbit_signed_dec22.md).
On that event [the inverse inequality (2)](wilson_current_products_pole_dec23.md)
gives $\operatorname{Re}D^{-1}(x,x)\ge1/8$ as a twelve-dimensional
form. Its squared Hilbert–Schmidt norm is at least $12/64$ by
the twelve diagonal entries. Keeping only $x=y$ in (2) gives
$$
        (1-o(1))\frac{12}{128}
            a^4\sum_{x\ {\rm sites}} f(ax)^2-o(1)
$$
as a lower bound. This proves (1). At each finite cutoff the
reading is real as well: the polynomial before skew projection
has spin-stripped factor
$\sum_{r=0}^{L-1}(1-D^\dagger D/100)^r D^\dagger/100$,
with the sum over geometric orders. It is $\gamma_5$-Hermitian
by moving $D$ through powers of $D^\dagger D$, and the same
transpose reversal using $D^TC=CD$ and
$(D^\dagger)^TC=CD^\dagger$ makes the field polynomial skew.
Thus on the invertible locus the residual single-site traces
of $\gamma_5$ times the inverse minus this polynomial are real,
and the cross contractions are real by (2). The singular locus
is Haar-null by the pole note.

In contrast the joint prescription [local products (4)](wilson_local_products_dec23.md)
has zero limit for this list, since there are no equation hits.
The missing two-position correction is necessary already after
removing the individual loops. This bound concerns a diagonal
singularity. It is not a separated non-Gaussian witness.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
