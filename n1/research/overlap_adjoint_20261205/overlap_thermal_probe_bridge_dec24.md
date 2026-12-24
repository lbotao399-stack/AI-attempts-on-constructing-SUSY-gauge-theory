# Conditional information through a fixed buffer at exponentially small mass

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.1 at C18 and D01. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the pressure and compression splits (1)–(3)](overlap_thermal_probe_log_dec24.md)
and [the physical height](overlap_thermal_probe_response_dec24.md)
through **4700023ec0570d1f4bf4df209b6458afc9830c49**.
Keep $e^{-B\beta}\le m\le e^{-b_0\beta}$,
$t=m/\sqrt{1-m^2}$, $\omega=\beta^{-7/16}$ and $\ell=1+\log\beta$.
Set $d=\lceil C_1\beta/\omega\rceil$ with a sufficiently large
fixed $C_1$. All conditional distributions below are in the
original one-Majorana law unless explicitly designated pure.

## 1. Two regions on a circle

Partition the sites in one axial coordinate cyclically into
two intervals $E_1,E_2$ with a length-$d$ buffer on each side
between them. Denote the union of the two buffers by $I$.
Assume both intervals have at least $d$ slices. For $j=1,2$
let $X_j$ be any fixed array of links with both endpoints
in $E_j$ at distance at least $d/4$ from $I$. Denote all
remaining links by $W$. The conditional mutual information
is the averaged divergence of the joint conditional law from
the product of its two conditional marginals. Then
$$
   \boxed{\displaystyle
     I_{\mathbb P_m}(X_1:X_2\mid W)\le
                  C N^3\ell^{53}\beta^{-21/16}.}                  \tag{1}
$$
No transverse restriction or upper bound on the lengths
of $E_1,E_2$ other than fitting in the circle is used.
The intervals can be chosen on either side of the spin seam.
Unlike [the separated sum bound (4)](overlap_spatial_information_dec22.md),
blob **1a2c0a7e12811a90cb1242599fe0381d7816658d**,
this estimate needs just two buffers and has no count
of positions of individual determinant entries.

At fixed $W$ the pure gauge conditional is a product of two
probabilities, since no plaquette meets both arrays. It gives
full conditional measure to the product of their allowed sets
where the original Wilson gap holds. The true conditional law
has density proportional to $p_m$ against this product.
The full mass is positive even in sectors with $D$ singular.
By the circle identity, with $12V$ slots,
$$
            p_m=(1-m^2)^{3V}\det(A^2+t^2)^{1/4}.                    \tag{2}
$$

## 2. Holding the buffer fixed

Use the sign polynomial from [strip §2](overlap_thermal_probe_strip_dec24.md)
truncated at order $\lceil C_2\beta\rceil$ in $A$, and
write $K$ for the square of this Hermitian approximation
plus $t^2$. Choose $C_2$ sufficiently large depending on
$B$ and the upper bound on $\log N/\beta$. Then
$$
          K\ge t^2,\qquad
          \|K-(A^2+t^2)\|\le V^{-2}t^2.
$$
Thus replacing the determinant in (2) costs at most
$C/V$ in absolute logarithm, by factoring out the positive
square roots. Every matrix entry uses paths of length at
most $R=4\lceil C_2\beta\rceil+2<d/10$ eventually.
Consequently the compression $K_I$ to $I$ and both matrices
$K_{E_j I}$ use only $W$. The two exterior diagonal blocks
are functions of $(W,X_j)$ separately. The exterior
off-diagonal block is zero.

Eliminating $K_I$ gives a Schur complement
$$
 \begin{pmatrix}L_1(X_1)&F\\ F^\dagger&L_2(X_2)\end{pmatrix}
     \ge t^2,\qquad F=-K_{E_1 I}K_I^{-1}K_{I E_2}.
$$
Here and below the dependence on $W$ is implicit.
The lower bound follows by minimizing the full quadratic
form on the eliminated variables. The determinant factor
$\det K_I$ is common. We claim that $F$, a function of
$W$ alone, has a truncation $F_0$ of rank $r(W)$ satisfying
$$
 \boxed{\displaystyle
  \|F-F_0\|\le V^{-2}t^2,\qquad
       \mathbb E_m r(W)\le C N^3\ell^{53}\beta^{-21/16}.}           \tag{3}
$$

Use the smallest rank giving this tolerance, with the
singular subspace strictly above it. To verify the bound
let $\varphi$ on the torus be distance from the sites of
$I$ within $R$ of $E_2$. Thus $\varphi=0$ on the buffer
support of $K_{I E_2}$ and $\varphi\ge d-2R-2$ on that
of $K_{I E_1}$. The latter holds also between different
buffers by the lengths of the two exterior intervals.
Apply the [weighted proof of (3)](overlap_thermal_probe_log_dec24.md)
to $K_I$ in place of $M$. The sign polynomial has uniform
exponential kernel bounds, term by term as in strip §2.
The conjugated-square estimate uses its own unconjugated
square, hence holds with the same fixed small $c$ after
decreasing it if necessary. The bound
$$
                \operatorname{Tr}\Phi(K_I)
                       \le\operatorname{Tr}\Phi(M)+C/V
$$
follows from the ordered eigenvalue difference $V^{-2}t^2$:
for $y\ge t^2$,
$|\Phi'(y)|=3f(y)/[(y+\omega^2)(1-f(y))]\le3/y$.
When evaluating $M$ use the actual original field, even
though its sign can depend on $X_1,X_2$.

Take $h=\beta$ in the inverse split. Undoing the weights
between the two buffer ends gives error at most
$$
          C\omega^{-2}\exp[\beta-c\omega(d-2R-2)]\le V^{-2}t^2
$$
for sufficiently large $C_1$. Choose this constant after the
fixed conjugation exponent, independently of the fields.
The rank is at most $C\operatorname{Tr}\Phi(K_I)/\beta$.
Use compression (1) on the two buffers and $d/\beta\le C/\omega$
to prove (3).

## 3. The determinant and the original conditional law

Replacing $F$ by $F_0$ and its adjoint by $F_0^\dagger$
leaves the Schur complement bounded below by
$t^2(1-V^{-2})$ and costs at most $C/V$ in absolute log
determinant. Fix a factorization $F_0=P Q^\dagger$ with
$r=r(W)$ columns on each side. Elimination and cycling give
the determinant of the new complement as
$$
 \det L_1\,\det L_2\,\det\left[
    1_r-(P^\dagger L_1^{-1}P)(Q^\dagger L_2^{-1}Q)\right].
$$
Use the empty determinant for $r=0$. Expanding the final
determinant in principal minors and then by Cauchy–Binet
uses at most
$$
        \sum_{\substack{0\le k\le r\\\mathrm{minor\ sizes}}}
                     {r\choose k}^2={2r\choose r}\le4^r
$$
products of bounded functions of $X_1$ and $X_2$ at this
fixed cutoff and $W$. The diagonal determinants can be
included in those factors. No rank estimate is made on
the fourth root of this polynomial.

For clarity, if $f$ is a sum of $n$ such products at fixed
$W$, the normalized density $|f|^{1/4}$ against the product
probability is bounded by $2^{1/4}n$ times a product
probability density. Indeed normalize each nonzero row by
dividing $f(x,\cdot)$ by the fourth power of its integral
of absolute fourth root. In their span modulo null functions
these rows are bounded in coordinates by compactness of
the unit sphere. Choose a basis from the rows attaining
at least half the supremum of the absolute coordinate
determinant. By Cramer's rule the coefficients of every
normalized row have modulus at most two. Its absolute
fourth root is bounded by $2^{1/4}$ times the sum of those
of the basis rows. Each basis term integrates to one.
Use their arithmetic mean for the second probability
and the first marginal for the first one.

The exact normalized conditional law divided by the
approximate normalized law is at most $e^{C/V}$ pointwise
by the determinant comparisons. Use this product competitor
and the chain rule for divergence against a product to get
conditional information at most
$C/V+(\log 2)/4+r(W)\log 4$. For rank zero the approximate
law itself is a product. These pointwise bounds need no
measurable choice of the auxiliary bases. Averaging and (3)
prove (1). This estimate does not assert independence of
neighboring links or small total variation on whole slabs.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
