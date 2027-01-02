# Tempered extension from separated readings

All results are in `Paper.Occupied`. The four source modules use the existing `WindowJets` and `WindowPeriods` modules, Mathlib smooth bumps in finite dimension and complex Hahn–Banach.

## Input and output

`lattice_tempered_direct` takes a single sequence of lattice parameters. For each word length and field column choose nonnegative integers m and b and a constant C. For each real t at least one, and each Schwartz test with support contained in
$$
  \{ x : \|x\| \le 2t,\quad 1 \le t\|x_i-x_j\|\text{ for every } i\ne j\},
$$
assume the following bound for all sufficiently large sequence indices
$$
 |\mathrm{latticeCorrelation}(f)|\le C t^b\,
 \max_{0\le j\le m}\sup_x\|D^j f(x)\|.
$$
The index from which the bound holds can depend on f and t. Each position is in `Paper.Space`. The product norm is the supremum of the position norms.

The result is one strictly increasing subsequence and a family of complex continuous linear functionals on the full Schwartz spaces. Convergence on that subsequence holds for every mixed field column and every compact test with pairwise distinct points on its support. The seminorm `jetSize w m f` is the maximum of the Schwartz seminorms of weights through w and derivatives through m. Each extension is bounded by a constant times `jetSize (m+b+1) (m+b+1) f`.

`lattice_tempered_subsequence` instead takes the cutoff limits on compact separated charts and the same bound on their readings eventually in the period. Its conclusion concerns the period subsequence after the cutoff limits. `lattice_collision_unique` proves agreement for any two extensions with a common derivative order q on every Schwartz test whose derivatives through order q vanish on all pair collision planes. This includes intersections of those planes.

## Estimates

`CollisionWindows` uses a smooth bump equal to one on the unit ball and zero outside radius two. At scale t the mask is its value at x/t times the product of the complementary bumps at t times each coordinate difference. Its derivatives of order j are bounded by a constant times $t^j$. The error is supported where $\|x\|\ge t$ or some pair distance is at most $2/t$. Replacing one coordinate by the other reaches a collision within that distance. The general argument works for a finite family of continuous linear maps B with a point in each kernel at distance at most $\|Bx\|$.

`CollisionJet` proves the bound
$$
 \mathrm{jetSize}(w,m)(f-\chi_t f)
 \le H t^{-r}\,\mathrm{jetSize}(w+m+r,m+r)(f)
$$
if all jets of order below $m+r$ vanish at collisions. At infinity the extra Schwartz weight pays for the derivatives of the mask. Near a collision, a term with i derivatives on the mask needs $r+i$ powers of distance from the derivative of f of order $j-i$. The mean value theorem on the segment from the collision point, applied $r+i$ times, uses derivatives through $j+r$. The weight at x is controlled by the weight along the segment since its length is at most two.

`CollisionExtend` sets $r=b+1$. For compact separated tests all jets vanish on the collision set. The increment between masked tests at t and 2t is supported in the window for 2t. The assumed bound therefore gives
$$
 |S(\chi_{2t}f)-S(\chi_t f)|
 \le C(2t)^b H(t^{-b-1}+(2t)^{-b-1})\,
 \mathrm{jetSize}(m+b+1,m+b+1)(f).
$$
The dyadic sum converges and the mask eventually fixes every compact separated test. Thus the functional on this subspace has a global continuous seminorm bound. Complex Hahn–Banach gives the required extension. For uniqueness at order q, apply the same error estimate with $m=q$ and $r=1$ to an arbitrary Schwartz test with zero q-jet along the collision set, then send t to infinity.

## Scope

The estimate on the physical trajectory remains to be proved. The argument establishes existence and finite jet dependence of the ambiguity. It leaves the sharper scaling degree for individual collision strata, classification of counterterms by physical dimension, and lattice symmetry and Ward restrictions open. It does not assert convergence of the original readings on tests meeting the diagonals.

Use the [finite replay](README.md) with the original imports to check these proofs.
