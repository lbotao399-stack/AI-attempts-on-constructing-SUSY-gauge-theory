# Sharp row size and a wrong way of taking a raw end

These are estimates at fixed fields. The lower bound is on an
operator row before pairing, with the original normalization of
the auxiliary column. It gives no lower bound on the integral
of a source word.

## 1. A lower bound on the genuine row

Take any compatible pair in (13), a fixed fine site $x$ and
a unit argument $v$ in plus spin for a creation, minus spin
for a removal. Write $E_*^\dagger$ as a map from fine to coarse,
using real wave here. At fixed $x$ sum the Euclidean norms of
the actual output components over **physical** coarse sites.
For sufficiently large $n,L$,
$$
 \sum_y\|E_*^\dagger(y,x)v\|
 \ \ge\ (1-C e^{-c n}) L^{-3/2}-C\Delta L^{21}.                    \tag{16}
$$
To see this use the expansion in (12). For its free direct part
choose **one** canonical ordered coordinate path per displacement
for all terms and entries, reversing it for the adjoint. Any
averaged paths from the actual formulas have already had their
differences to this path retained in (9). This convention also
allows different source and target species for the two adjoints.
There is at most one coarse image of each physical site with
$|z|_\infty<n/3$ relative to the parent. For this displacement
undo its actual unitary color transport and AP sign at the output
of the fixed argument. Use any unitary for other sites. By
the triangle inequality the sum of norms dominates the norm
after those rotations and summation. The terms on the small
images are now exactly the free direct terms on $v$ since
the free coefficients are color blind. At most twice the
absolute tail of (7) is lost to other images, including possible
cancellations. The complete free sum is the value at zero
momentum given following (7). The error has its physical
absolute sum bounded by (12). This proves (16). Such a choice
of output test can depend on $x$ and the data. It is used only
to estimate the norm. In particular it is no simultaneous
change of gauge frame turning the connection flat.

## 2. A genuine odd configuration on which to check the convention

Fix any rank-four $b$. At microscopic birth take $M=1$, so
$G_J=0$, and first evaluate the word kernels at zero wave,
as in A/inherited §2. Use the Cartan field of F/anchors
109–154 with the integral lift $K$, $\operatorname{Pf}K=1$,
constant potential zero, and fine side $Ln$. Use coordinates
shifted to the chosen cuts on this grid, or first use the
link cochain moving its corrected signs to those cuts. The
neutral color is the third Pauli axis. By F/anchors (2) the
physical fine operator has exactly one charged zero pair for
all sufficiently large sides. Its neutral color has the four
AP signs and no zero.

Take the actual coarse links to be the straight fine products
between roots. In expanding a coarse square each of its $L^2$
corrected faces is diagonal with value
$\exp(-i\sigma_3\pi K_{\mu\nu}/(Ln)^2)$. The shifted signs of
the whole square multiply to its coarse correction by
$q_{Ln}=q_n\circ\pi$. The corrected result is therefore
$\exp(-i\sigma_3\pi K_{\mu\nu}/n^2)$. The actual bare gauge
weight is strictly positive at large $n$. At fixed $L$ and
running parameters take $n$ sufficiently large for these
chords to fit the prescribed weak tests and hard caps.
Each tested root-to-root sample agrees with the straight
transport to $O_L(n^{-2})$ by the same swaps. So do the
minimizing predictors by A/repair (3)'s trial comparison,
including the fixed positive comparison weights. The normalized
noise kernel is on its small-discrepancy branch. Thus there
is no repair and no clipping for the auxiliary trees. The
example is available at fixed depth by enlarging the physical
period through its allowed values. It does not assert an
event of fixed probability in a growing number of variables.

Both projections and the auxiliary column restrict exactly to
the free four-AP problem on the neutral color. Indeed every
retained parallel transport fixes that line. A change to a
tree gauge conjugates these statements at the endpoints.
The sign spectral calculus respects the reducing subspace.
There is no coupling to the complementary two charged colors
in the zero-wave microscopic open kernel. The free symbol on
this line is therefore an actual restriction of the one-step
matrices on odd links.

## 3. Deleting a different projection costs three powers of side

An unprojected fine argument in (3) is legitimate. To quantify
a possible misreading, replace **in the graph expression (6)**
$P_+ H$ by $P_+$ or $P_-(1-H)$ by $P_-$. Call the resulting
neutral kernel $\widetilde E$. This operation feeds a coarse
spinor into the bare graph with no control at its pole.
It differs from canceling $H$ on the right of $K A_G H$
by the exact algebraic identity $K A_G(1-H)=0$.

Fix a fine offset $r$. For this erroneous expression on the
actual example in §2, both ends have
$$
 \sum_y\|\widetilde E(r,y)\|\asymp n L^{-3/2},\qquad
 \sum_y(1+d(0,y))^2\|\widetilde E(r,y)\|
                       \asymp n^3 L^{-3/2},                         \tag{17}
$$
where $d$ is the coarse periodic distance to the parent cell.
These are unweighted and polynomially weighted matrix sums
without an exponential. The singular block is minus from plus
for the hole and plus from minus for the particle. Taking the
adjoints, these bad blocks are tested by
the fine minus removals and plus creations of the physical
$X=P_+J_{\rm spin}a^\dagger_{\rm op}+P_-a_{\rm op}$ itself.
The spurious loss is already present in the erroneous open
rows on these chiralities. Restoring the coarse ranges in (6)
recovers the correct formula. There is no conclusion here of
a physical source divergence.

For the hole take the singular block of the inverse alias
transform. Near $p=0$ its symbol is
$$
 L^{-3/2}\left(-2i\,\frac{\gamma_{-+}\cdot p}{|p|^2}+O(1)\right).
$$
This follows from $X_0=-i\gamma_{-+}\cdot
(2L p/|p|^2+O(1))$, $h_L(p/L)^4=1+O(|p|^2)$ and
$e^{ip\cdot r/L}=1+O(|p|)$. The nonprincipal terms are
summably bounded as in inverse §3. The particle expression
has the corresponding reflected block up to sign. Project onto
the fourth Clifford component by a fixed normalized spin trace.
The other three drop out by the Clifford trace relation.
At $p=(\pi/n)(1,1,1,1)$ this scalar alone costs
$\gtrsim n L^{-3/2}$ in absolute value, proving the first lower
bound. Apply a central second difference in $p_1$ of step
$2\pi/n$ at this same momentum. All three evaluations are on
the four-AP mesh. The leading scalar after removing the common
$-2i n L^{-3/2}/\pi$ has difference
$1/12+1/4-2/4=-1/6$. For either block this forces a difference
of magnitude $\gtrsim n L^{-3/2}$. The position multiplier
is bounded by $(2\pi d(0,y)/n)^2$. This gives the second
lower bound without taking any infinite-volume Fourier limit.
In fact, with the same prefactor the four leading components
of the difference give the vector $(-1/2,-1/6,-1/6,-1/6)$
of squared norm $1/3$. Its chiral Clifford block has that
squared norm on **each** unit spinor. Using the adjoint
difference on an individual unit fine spinor and applying
the triangle inequality as above therefore gives the same
lower order already on each corresponding raw chirality of
the neutral line. The undifferenced block at the first
momentum has the same property with vector $(1,1,1,1)/4$.

For the upper bounds multiply the periodic cell symbol by a
smooth cutoff zero for $|p|\le1/n$ and one for $|p|\ge2/n$
near zero. It has identical AP samples. On a dyadic annulus
$|p|\asymp r_0$ the symbol has derivatives of fixed orders
$j\le6$ bounded by
$C_j L^{-3/2} r_0^{-1-j}$. Use Cauchy at a small constant
fraction of $r_0$ for the principal alias, by the cone bound
of A/bands §2, and the common strip for all other aliases.
The bounds are uniform in the fine offset and hold also for
the cutoff pieces by scaling. The part away from zero has
fixed derivative bounds of order $L^{-3/2}$ by alias
reindexing. A smooth annular partition with the same derivative
scaling therefore gives for the Fourier coefficient at $z$
of a single annulus the bound
$C L^{-3/2} r_0^3 (1+r_0|z|)^{-6}$ by integration by parts.
Its absolute sum is $\le C L^{-3/2}/r_0$. Summing geometrically
to scale $1/n$ and periodizing with the AP signs proves the
first upper bound. The second follows by the diameter bound.
This proves (17).

In (16) the true compression already handles the mandatory
zero line. The spurious loss in (17) occurs in a color
**without** that line. No extra mass, rank deletion, or
replacement of the integrated cofactor is justified.
