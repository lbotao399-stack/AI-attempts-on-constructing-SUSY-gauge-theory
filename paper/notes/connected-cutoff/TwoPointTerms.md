# Two-point contact terms

Take two tempered extensions `T,U` of the same separated two-point data.
For constants $C,D\ge0$, assume their common weight and order give
$|T f|\le C\,\mathrm{jetSize}(w,m;f)$ and
$|U f|\le D\,\mathrm{jetSize}(w,m;f)$.
Equality on compact tests supported off the diagonal suffices.

In `Paper.Occupied.TwoPoint`, let $x=(x_0,x_1)$, $z=x_1$ and
$y=x_0-x_1$. The smooth transverse cutoff $\chi$ equals one on
$\|y\|\le1$ and zero on $\|y\|\ge2$. For an ordered list
$p:\mathrm{Fin}\,j\to\mathrm{Fin}\,4$, the two maps in
`normalJet_apply` and `monomial_apply` are

$$
\begin{aligned}
(\mathrm{normalJet}_{j,p}f)(z)
 &= D^j f(z,z)[(e_{p(i)},0)]_{i\in\mathrm{Fin}\, j},\\
(\mathrm{monomial}_{j,p}g)(x)
 &= \frac{\chi(y)}{j!}\left(\prod_{i\in\mathrm{Fin}\,j} y_{p(i)}\right)g(z).
\end{aligned}
$$

Here $e_a$ is the $a$-th Euclidean coordinate vector. Both maps are continuous and complex linear between
the indicated Schwartz spaces. The theorem `contact_terms` gives

$$
(T-U)f=\sum_{j=0}^{m}\sum_{p:\mathrm{Fin}\,j\to\mathrm{Fin}\,4}
   \mathrm{coefficient}_{j,p}(\mathrm{normalJet}_{j,p} f),
\qquad
\mathrm{coefficient}_{j,p}=(T-U)\circ\mathrm{monomial}_{j,p}.
$$

All derivatives act on the test. An expression with distributional
derivatives of the delta would move a sign $(-1)^j$ to the coefficient.
The coefficients are symmetric in the derivative indices, satisfy a
bound by a constant times the same one-point seminorm of weight $w$
and order $m$, and inherit every common spacetime translation symmetry.

To prove the identity, `deriv_term` differentiates a homogeneous term
near the diagonal. A derivative along $(v_0,v_1)$ produces the term
of the same degree applied to the derivative along $(v_1,v_1)$ plus
the preceding degree applied to the derivative along $(v_0-v_1,0)$.
The degree-zero term has no preceding contribution. A term of degree
$j$ vanishes to every order below $j$ on the diagonal. Induction now
matches every derivative through $m$ for the truncated polynomial.
The earlier theorem `lattice_collision_unique` kills the remainder.

`lattice_contact_terms` retains the common subsequence and all column
limits of `lattice_tempered_invariant`. In the two-field sector it
applies the formula at order $m(2,l)+b(2,l)+1$ with weight eight
larger. It still requires the stated separated-window power estimate.
It neither selects contact coefficients from microscopic data nor
proves convergence on coincident tests or uniqueness of the subsequence.
