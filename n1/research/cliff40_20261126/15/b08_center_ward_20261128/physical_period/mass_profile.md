# Attenuation of a local mass change in the unrestricted Wilson–Majorana law

Issue 149, B08.3. Li Botao, human operator. OpenAI Codex, derivation. Input `bc04bb6` on PR 207. Fix the reference mass $a=1/2592$. A site-dependent mass is used below to interpolate the original Berezin integral. Taking it constant at either endpoint gives the original regulator.

### A bound for every configuration and source minor

Write $D_0$ for the massless Wilson matrix on the thermal torus and $D_a=D_0+aI$. The four directional hopping operators are unitary, including the antiperiodic seam, since the two complementary spin projections on an axis commute with its forward and reverse shifts. Thus $\|4I-D_0\|\le4$, $\|D_a\|\le8+a$ and
$$
 D_0D_0^\dagger\le 8\operatorname{Re}D_0,\qquad
 \operatorname{Re}D_a\ge aI.
$$
For a unit spin-color vector $w$ supported at one site, $\|D_0^\dagger w\|^2=16+4=20$. The center contributes 16, and each distinct pair of forward and backward neighbors contributes the sum of the squared complementary spin projections, equal to one. This applies at every admitted period.

Set $V=(D_0-aI)D_a^{-1}$. Multiplication on the left by $D_a$ and on the right by $D_a^\dagger$ gives the first equality below. Commutation of $D_0^\dagger$ with $D_a^{-\dagger}$ gives the last estimate:
$$
 I-VV^\dagger=4aD_a^{-1}(\operatorname{Re}D_0)D_a^{-\dagger},\qquad
 1-\|V^\dagger w\|^2
 \ge\frac a2\|D_a^{-\dagger}D_0^\dagger w\|^2
 \ge\frac{10a}{(8+a)^2}.
$$

Let $m_x\in[-a,a]$ be the real mass at site $x$, $M$ its diagonal matrix and $t_x=(a-m_x)/(2a)$. With $T$ diagonal of entries $t_x$,
$$
 (D_0+M)D_a^{-1}=(I-T)+TV.
$$
Every row at $x$ therefore has norm at most
$$
 q_x=1-t_x\left(1-\sqrt{1-10a/(8+a)^2}\right).
$$
The same holds after conjugation by the original on-site unitary charge conjugation matrix $C$, because the single-site estimate holds for every $w$. We have not interchanged $T$ and the hopping operator.

Let $I$ now denote a list of $2j$ distinct source coordinates. Delete those rows and columns of $C(D_0+M)$ to form its original complementary Pfaffian. Divide its absolute value by the positive reference $|\operatorname{Pf}(CD_a)|$. Then
$$
 \frac{|\operatorname{Pf}([C(D_0+M)]_{I^c,I^c})|}
 {|\operatorname{Pf}(CD_a)|}
 \le a^{-j}
 \prod_{\substack{i\notin I\\\mathrm{spin,color,site\ coordinates}}}
 q_{x(i)}^{1/2}.
$$
Indeed add $z$ times a skew matrix pairing the $2j$ coordinates in $j$ disjoint unit pairs. The leading coefficient in degree $j$ of the resulting Pfaffian is the complementary Pfaffian up to sign. After right multiplication by $(CD_a)^{-1}$ each changed row has norm at most $1+|z|/a$. The untouched rows have their preceding bounds. Square the Pfaffian and use Hadamard's determinant inequality. Divide its square root by $|z|^j$ and send real $z$ to infinity. This argument includes singular matrices at the target profile.

In particular, if exactly the sites in $S$ are set to $-a$ and all others to $a$, put $q=\sqrt{1-10a/(8+a)^2}$. The vacuum ratio is bounded by $q^{6|S|}$ and the two-gluino coordinate ratio by $a^{-1}q^{\max(0,6|S|-1)}$. For an original four-spin separated Ward trace the two-gluino bound is multiplied by at most $1728N^3$, or $864N^3$ for the three-plane mixing sink. Each plane has colour-vector one-norm at most $2\sqrt3$, the source average is normalized, the sink has $N^3$ sites, and the centered absolute coefficients sum to one. The signed contractions and both centered translates are retained in the actual observable. Two independent histories give the corresponding products. The bounds hold pointwise before any gauge integration. They survive integration against the original positive-reference Wilson–Majorana probability and against that probability conditioned on any fixed October gauge output. For a homogeneous mass the [earlier spectral estimate](../physical_sampling.md) has a stronger exponent. The present exponent counts the sites changed on an arbitrary subset.

### What the positive endpoint samples

On a fixed gauge field the oriented vacuum polynomial in independent site masses is $\operatorname{Pf}(C(D_0+M))/\operatorname{Pf}(C)$. Its degree at one site is at most six. For complex site masses of positive real part the Hermitian part of $D_0+M$ is positive definite, so the polynomial is nonzero. Its coefficients are real by the Wilson Majorana reality relation (equivalently square the polynomial, use $\gamma_5$-Hermiticity on the real orthant, and use the positive leading orientation). On strictly positive real site masses it is positive by continuation.

Every coefficient is nonnegative. For details, differentiation with respect to one variable preserves right-half-plane stability or gives the zero polynomial. For fixed remaining variables in their half-planes, the leading coefficient of a degree-$d$ slice never vanishes if the polynomial genuinely has degree $d$ in that variable: this coefficient is the locally uniform limit of $R^{-d}P(R,\cdot)$ as positive $R\to\infty$. Hurwitz's theorem makes that limit either identically zero or nowhere zero on the product domain (apply the one-variable theorem on a complex line through any proposed zero). Gauss–Lucas then gives stability of the derivative. On the positive real orthant, each univariate real slice has all roots in the closed left half-plane. Its leading coefficient is positive since the slice is positive there. Its linear real factors and conjugate quadratic factors all have nonnegative coefficients. The derivative is therefore positive on the orthant whenever it is nonzero. Iterate in the desired variables and take the limit to the origin to obtain the coefficient assertion.

Multiply each coefficient by $a$ to the total monomial degree and divide by the original vacuum polynomial at $a$. This is a probability on site counts from zero through six. The expectation of minus one to the total count in a subset $S$ is exactly the oriented Pfaffian ratio for changing precisely those masses to $-a$. Integrating the count law under the original positive sea, with any positive mass-independent October observation likelihood, preserves both the identity and the bound. No fine gauge field is excluded.

For $K$ disjoint prescribed site sets of size at least $b$, record the parity of each count. Fourier inversion on the $K$ binary coordinates and the bound $q^{6b|J|}$ on the moment of any subfamily $J$ give, for every prescribed parity word $w$,
$$
 \big|2^K\Pr(w)-1\big|\le (1+q^{6b})^K-1.
$$
These counts represent the mass polynomial of the vacuum. The signs of the integrated Ward numerator and denominator still depend on the source coefficients.

The [independent analytic review](../reviews/mass_profile.md) strengthens the one-site defect to $200a/(576+192a+20a^2)$ at every admitted period. The [free thermal calculation](check_mass_profile.py) verifies 49 positive local coefficients, all four two-site parity moments and 16 source cofactors by exact rational arithmetic.
