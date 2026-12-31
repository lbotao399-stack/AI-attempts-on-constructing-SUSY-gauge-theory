# Independent checks with noncommuting derivatives

Run `python3 -I -B -Werror check_shears.py`. The
[script](check_shears.py) uses integer vectors with three color
components. A fixed table gives symmetric ordinary derivatives
through order four of each of four potentials and four spinor
coefficients. These data define actual polynomials by Taylor's
formula. For example, for each potential the coefficient of
$x^\alpha$ is the tabulated derivative divided by $\alpha!$.

In the first computation the potential is pulled back directly.
If the displacement is $\epsilon x_i^p e_j/p!$, $\epsilon^2=0$,
the order-$\epsilon$ part is
$$
 \frac{x_i^p}{p!}\partial_j A_k+
 [k=i]\frac{x_i^{p-1}}{(p-1)!} A_j .
$$
Only composition acts on a spinor coefficient. Multiplying by
$x_i^p/p!$ and taking an ordinary derivative list with $m$ copies
of $i$ gives the shorter list with coefficient $\binom mp$.
The script reconstructs curvature and then iterates the ordered
covariant derivatives. Each cross product is differentiated by
splitting the positions of the ordinary derivative list in all
possible ways. Direct checks of
$[\nabla_i,\nabla_j]v=F_{ij}\times v$ give 168 nonzero
commutators among 320 cases.

The second computation uses only undisturbed field values and the
two [slot rules](pullback.md). The inputs cover all 16 ordered
curvature components and four spin components, each with every
ordered derivative list of length zero through three. Thus there
are $20(1+4+16+64)=1700$ letters. The test compares three-component
vectors exactly.

| Operation | Comparisons | Nonzero results | Disagreements | Errors after mutation |
|---|---:|---:|---:|---:|
| All 16 linear shears | 27,200 | 14,400 | 0 | 6,120 |
| Four diagonal quadratic variations | 6,800 | 1,520 | 0 | 704 |

For the linear mutation the script omits both curvature positions.
For the quadratic mutation it omits the contribution of later
derivative positions. A curvature letter with no derivatives
can already detect the first error. A spinor with two repeated
derivatives can detect the second.

The script checks the counts and a SHA-256 digest of the complete
comparison stream. This probes the geometric formulas on explicit
inputs. The universal claims about smooth fields, their quotient
and arbitrary derivative order are proved in Lean.
