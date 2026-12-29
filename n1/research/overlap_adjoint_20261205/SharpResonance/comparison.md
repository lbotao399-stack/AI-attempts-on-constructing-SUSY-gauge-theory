# A sharp cofactor comparison from strictly positive masses

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
task overlap-adjoint-20261205, D01.2, adjoint overlap.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 29 December 2026 UTC.
[Input e66fb8616ac367260cff3679c71cb8546f0efd82](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e66fb8616ac367260cff3679c71cb8546f0efd82).

## 1. Comparison source

Use [Positive §§1–4](positive.md) on the original fitted
measure and all its hypotheses. At any one cutoff take a list
of $m$ ordinary rows $r_i$ in its prescribed order, including
combinations of retained rows, microscopic measured rows or
both. The rows may be functions of the whole history. Split
into chiralities if needed. Use $E_c$ for the **whole** projection
at each distinct singular height of the original $D$, including
zero. Each position has a separate copy of this finite set.

Write $\mathcal W_s(z;\mathbf c)$ for the vector of all ordered
coefficients on $r_i E_{c_i}$ followed by the output $B$,
using $e^{-z X^T C X/2}\Psi$ as in Positive §4. In particular
$\mathcal W_s(0;\mathbf c)$ is the requested massless coefficient
with every displayed slot resolved. At $0<z<1$ this is computed
without the massless occupied ket. Use the original positive
Pfaffian $p_z$ and the centered contractions on the same rows
with matrix
$$
                     \frac{D_z^{-1}-1}{1-z}\,C^{-1}.               \tag{1}
$$
Indeed [Words (4)](../overlap_occupied_words_dec24.md) gives
the ordinary massive centered polynomial with source
$\sqrt{1-z}$ times its argument in the insertion formula.
Thus evaluating that massive polynomial at each original row
divided by $\sqrt{1-z}$ gives exactly (1), including this
factor on the output coordinates. No wave or physical row
normalization is refitted. The nonspectral contact exponential
is kept apart. In particular one must not replace the equation
contact by a massive equation of motion.

The circle relation $D+D^\dagger=2D^\dagger D$ gives
$$
                  D_z^\dagger D_z=z^2+(1-z^2)D^\dagger D .
$$
The projectors in the massive calculation are literally the
same, in the same order. Use the original height $c$ on their
labels. There is no comparison of a discontinuous test at
two different spectral arguments. Formula (1) has norm at
most $1/z$. To see both this and the signs, take the block of
[Words §2](../overlap_occupied_words_dec24.md) with
$s_c=\sqrt{1-c^2}$ in this calculation and $J_{12}=1=-J_{21}$.
Its contribution to $p_z$ and its skew matrix (1) are
$$
         c^2+z^2s_c^2,\qquad
       \frac{1}{c^2+z^2s_c^2}
          \begin{pmatrix}
           z s_c^2 J& c s_c J\\ c s_c J&-z s_c^2 J
          \end{pmatrix}.                                          \tag{2}
$$
The norm is $s_c/\sqrt{c^2+z^2s_c^2}$. Multiplying by that empty
coefficient, the four-slot coefficient is $-s_c^2$. An
unmatched line of sign $\sigma$ has empty coefficient $z$
and skew matrix $\sigma J/z$. Its two-slot coefficient is
$\sigma$ at **every** mass. A matching line contributes one.
These undivided polynomials continue through zero, with the
entire compulsory exterior of
[Saturation (1)](../overlap_mixed_saturation_dec25.md).
For a tied height the explicit blocks may be used to prove
the formulas, but none is selected separately in the source.

## 2. Absolute series on all independent heights

Take $0<R<\rho$, with the radius $\rho$ of Positive.
For a list of nonzero rows the following is a pointwise
bound, with coefficient extraction in the mass variable.
It extends to zero rows by multilinearity.
$$
 \boxed{\displaystyle
 \sum_{\substack{j\ge0\\\mathrm{mass\ powers}}} R^j
 \sum_{\substack{\mathbf c\\\mathrm{height\ tuples}}}
       \|[z^j]\mathcal W_s(z;\mathbf c)\|
  \ \le\
   2^m\sqrt{m!}\ P_s(\rho)
               \prod_{i=1}^m \frac{\|r_i\|}{\sqrt{\rho-R}} .}       \tag{3}
$$
In particular there is no cost per retained spectator in (3).
An auxiliary row of the full output can be displayed as an
additional $r_i$ when its own filter is required. The proof
retains the occupied ket when the microscopic vacuum vanishes.

For a microscopic line set $A$, insert all of its signed complete
pairs and leave $m$ individual ordered microscopic slots free,
with the same $B$ output. Let $T_A$ be this tensor in the
orthonormal fine coordinates, with Hilbert norm including
the entire output. For a projection on a tuple of heights, the
corresponding tensor block acts on the product of the projected
rows. These blocks are orthogonal. Use the adjoint projections
on the dual slots, or equivalently identify each row with its
Riesz vector and use the original orthogonal decomposition.
Cauchy–Schwarz over all tuples gives
$$
 \sum_{\substack{\mathbf c\\\mathrm{height\ tuples}}}
     \|T_A(r_1 E_{c_1},\ldots,r_m E_{c_m})\|
                  \le \|T_A\| \prod_{i=1}^m\|r_i\| .                \tag{4}
$$
Here the row vectors are the **same across tuples**. Joint masks
bounded by one can be imposed afterwards. One cannot apply (4)
to a new arbitrary maximizing row at each height.

For $l$ ordinary complete lines in ordered positions define
$$
       H_l(A)=\sum_{\substack{e_1,\ldots,e_l\\
                                      \mathrm{microscopic\ lines}}}
                  P_s(A,e_1,\ldots,e_l),\qquad H_0(A)=P_s(A).
$$
Use distinct labels even when they have equal rows. Repetitions
in one complete factor give zero. In
[Variation (1)](../overlap_division_variation_dec24.md) extract
power two on each line in $A$, power one on each of $m$ further
labels, and set every output strength to one. Each of the
two paired factors contains all of $A$. Sum the further
labels over all ordered choices of coordinate lines. On the left
the two spin choices at each label give all individual coordinate
indices, with their original order up to signs inside the norm.
On the right each label goes to one factor. Thus
$$
        \|T_A\|^2
          =\sum_{\substack{0\le l\le m\\\mathrm{assignments}}}
                         \binom ml H_l(A)H_{m-l}(A).                \tag{5}
$$
Both sums on the right are on this same draw. In particular
a line repeated across the two factors is allowed. This
distinction is necessary even for $m=2$.

There is an exact count of these moments. For each final line
set $D'$ the added $l$ entries are any ordered selection from
it. The other entries give $A$ uniquely. Consequently
$$
 \begin{aligned}
 \sum_{\substack{A\\\mathrm{line\ sets}}} R^{|A|}H_l(A)
   &=l!\sum_{\substack{D',\, |D'|\ge l\\\mathrm{line\ sets}}}
                   \binom{|D'|}{l} R^{|D'|-l}P_s(D')\\
   &\le l!\,(\rho-R)^{-l}P_s(\rho).
 \end{aligned}                                                      \tag{6}
$$
The last step takes one term of $[R+(\rho-R)]^{|D'|}$.
Use the square root of (5), bounding it by a sum over subsets.
Apply Cauchy–Schwarz in $A$ to each subset with weight
$R^{|A|}$. By (6) the constant is at most
$$
 \sum_{\substack{0\le l\le m\\\mathrm{assignments}}}
     \binom ml\sqrt{l!(m-l)!}\le 2^m\sqrt{m!}.
$$
Now (4) proves (3) since each mass coefficient is exactly
the sum of the corresponding complete sets, with no factorial
left over. The true height sum has been taken **before**
the bracket, with no separate absolute values on individual
Wick terms. Nothing in this argument uses $p_0^{-1}$, a weak
spectral gap, a bound on the rank, or the alignment of the
low subspace with a spatial basis.

## 3. A common finite set of positive inputs

Take $R=\rho/2$, $h=\lceil(1+x_N)^2\rceil$ and let the
$h+1$ masses $z_j$ be the affine images of $\cos(j\pi/h)$,
$0\le j\le h$, in the interval
$$
                   [\,R/(2(h+1)^2),\, R/2\,].
$$
Let $w_j$ be the corresponding Lagrange cardinal values
at zero. Use these numbers once on the **whole** polynomial,
including its scalar component. Denote the comparison by
$$
 \widehat{\mathcal W}_s(\mathbf c)=
       \sum_{\substack{0\le j\le h\\\mathrm{mass\ nodes}}}
                         w_j\mathcal W_s(z_j;\mathbf c).            \tag{7}
$$
The weights are independent of every row, projector, link,
background rank, source degree and observable. Their signs
alternate because zero is outside the interval. The Chebyshev
polynomial of degree $h$ takes alternating values of modulus
one at the nodes. Its value in modulus at zero therefore gives
the sum of the absolute weights, as in
[Positive interpolation (3)](../positive_mass_source_interpolation.md)
but directly in $z$, with no evenness requirement:
$$
       \sum_{\substack{0\le j\le h\\\mathrm{mass\ nodes}}}|w_j|
        =\cosh\big(h\log(1+2/h)\big)\le\cosh 2 .                    \tag{8}
$$
Indeed the absolute transformed evaluation point is
$((h+1)^2+1)/((h+1)^2-1)$, the hyperbolic cosine of
$\log((h+2)/h)$. Every degree through $h$ is exact.
For higher degree $l$, the monomial error is at most
$\cosh(2) 2^{-h-1}R^l$. Hence (3) proves on every history
$$
 \boxed{\displaystyle
 \sum_{\substack{\mathbf c\\\mathrm{height\ tuples}}}
      \|\mathcal W_s(0;\mathbf c)-\widehat{\mathcal W}_s(\mathbf c)\|
       \le 2^{-h-1}\cosh(2)\,2^m\sqrt{m!}\,P_s(\rho)
            \prod_{i=1}^m\frac{\|r_i\|}{\sqrt{\rho/2}} .}           \tag{9}
$$
There is no Taylor extrapolation of the spectral projections.
The powers cancel at the same tuple on the same draw, before
the norm. The comparison uses only (1) and positive Pfaffians.
One need never invert the massless operator.

Since $x_N=x_s+(N-s)\ell$ and $a=a_s L^{s-N}$, with
$\ell,L$ fixed on the plateau, the loss for any fixed $m$ and
$\|r_i\|\le\sqrt a\,P_N$ has logarithm bounded by
$C_m(1+x_N)$. The same is true for any fixed powers of $a^{-1}$
in the data. By Positive (1) and (9), the bracket is bounded
by $C_m\exp[-(\log 2)x_N^2/2]$ eventually, also after
multiplication by any prescribed fixed power of $a^{-1}$.
The massless vacuum in the bracket is the original one.
If using normalized massive readings the factor at node $j$
is $[p_{z_j}]$ computed in those same vacuum units. It is
between one and $1+o(1)$ by Positive (1). Replacing it by
one **inside** the extrapolation is not justified by this
alone.

The number of masses is quadratic in the depth on a fixed
plateau. The inverse norm costs at most $4(h+1)^2/\rho$.
Each absolute sharp input has a polynomial bound in $a^{-1}$
at fixed degree by (3). Equation (8) bounds the cost of
additive errors in the inputs. It gives no relative condition
number for a vanishing coefficient. The next note gives a
fixed-node version, the physical contact estimate and the
order of the limits.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
