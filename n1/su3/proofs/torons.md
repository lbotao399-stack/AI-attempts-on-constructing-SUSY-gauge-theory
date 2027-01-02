# Compact weak-coupling residue in rank two

OpenAI Codex, 2027-01-01. Input for the Ward calibration. Compare the
[SU(2) residue](../../research/overlap_adjoint_20261205/ward_mass_compact_residue.md).
A logarithmic central term in SU(2) came from a borderline integral
over four Lie algebra elements. In SU(3) that integral is finite.
We treat the repeated-eigenvalue region explicitly.

Use the [physical box](finite.md) at fixed $N$ with $V=N^4$ and
$\beta=6/g^2$. Remove the common constant $e^{6\beta V}$.
Throughout this note all constants may depend on $N$.
The Wilson action $S_W$ of [ward §1](ward.md) is precisely
$\sum_p\|1-P_p\|_{\rm HS}^2$. Use Lie norm $|X|^2=-2\operatorname{tr}X^2$
for anti-Hermitian coordinates, so a face with log $X$ costs
$|X|^2/2+O(|X|^4)$.

## 1. Reduction to four holonomies, with a global majorant

Gauge-fix the based spanning tree of the fundamental box by transports
from zero along successively increasing axes. Its $V-1$ Haar coordinates
integrate to one for gauge singlets, by successive translations.
Keep the four winding links on the coordinate lines through the origin.
They are the based holonomies $h_\mu$ since all preceding links of
each line belong to the tree. There are $3(V-1)$ other free links.
In this tree frame each is within $C_N\sqrt{S_W}$ of a fixed word
in $h_\mu$ and inverses. Indeed close that edge by tree paths and
move its word to a coordinate winding representative by commuting
steps, cancelling backtracks and translating winding lines. Every
elementary move costs one face defect up to unitary multiplication.
There are finitely many chosen homotopies for this box. The four
holonomy commutators likewise bound by $C_N\sqrt{S_W}$ by filling
the winding rectangles. Thus
\[
 S_W\ge c_N\left(\sum_e\|U_e-W_e(h)\|_{\rm HS}^2+
       \sum_{\mu<\nu}\|h_\mu h_\nu-h_\nu h_\mu\|_{\rm HS}^2\right)
 \tag{1}
\]
where the edge sum is over the remaining $3(V-1)$ links.
This controls even fields far from any selected flat chart. Integrating
these independent Haar variables against the resulting Gaussian upper
bound costs at most $C_N g^{24(V-1)}$ by compact smooth coordinates.
The same majorant with a smaller coefficient applies with any fixed
power of $S_W/g^2$ inserted, by exponential absorption.

## 2. The two-by-two block and the exceptional orbit types

First, for four bounded $\mathfrak{su}(2)$ variables $y_i$,
\[
 \int \exp(-c\textstyle\sum_{i<j}|[y_i,y_j]|^2/t^2)\,dy
 \le C t^6(1+|\log t|),\qquad 0<t\le1/2. \tag{2}
\]
Take the longest vector of length $r$ in the real three-dimensional
cross-product model, paying four choices. The other three have
parallel intervals of length at most $2r$ and six perpendicular
coordinates controlled on scale $\min(r,t/r)$. Integrate
$C r^5\min(r,t/r)^6\,dr$ across $\sqrt t$. The identical upper
bound holds for four SU(2) matrices with ordinary matrix commutators.
Outside neighborhoods of the two centers a longest imaginary quaternion
part is bounded away from zero. Diagonalize that element. On each
of the other three copies the two perpendicular quaternion coordinates
have bounded joint density on the unit disk by projection of Haar
on $S^3$ (polar coordinates in the other two coordinates give a constant).
This gives $O(t^6)$. If all lie near the centers, the imaginary-vector
coordinates have bounded Jacobian and the commutator is twice the
cross product, so (2) applies.

Fix neighborhoods of the three scalar matrices in SU(3).
If some $h_i$ lies outside them, it has an eigenline separated from
the remaining pair by a fixed positive distance. This follows by
compactness since a triple with no isolated point is scalar. Diagonalize
only $h_i$, retaining its eigenvalues and the remaining torus of
frames as necessary. The off-block parts of the other three matrices
are controlled by their commutators with $h_i$. Outside a fixed
tubular neighborhood of $S(U(1)\times U(2))$ their cost is exponentially
small. Inside, use normal coordinates at this subgroup, of real
codimension four per matrix. Their distances to the subgroup are
bounded by a constant times the off-block norm, by the invertible
normal differential there. Replacing the three matrices by the
subgroup projections changes all commutators by at most a constant
times these distances. Hence the original sum of squares bounds below
a fixed multiple of the sum of squared normal coordinates **plus**
the sum of squared subgroup commutators.

For the selected $h_i$ one must still integrate the internal two-by-two
variable. In local spectral coordinates choose the isolated line
(first a base in $\mathbb{CP}^2$), and a unitary two-by-two matrix
on its orthogonal plane. The remaining scalar is fixed by determinant.
The dimensions agree.
Four real line coordinates and four real $U(2)$ coordinates make eight.
The volume density is bounded on finitely many such charts by smoothness
of the conjugation map on compact subcharts. For the other matrices
use the same frame and the bounded tubular Jacobians. The subgroup
is a finite quotient of $U(1)\times SU(2)$ and scalar phases drop from
commutator norms. Integration of the twelve normal coordinates costs
$O(g^{12})$ and (2) costs $O(g^6(1+|\log g|))$. Thus the contribution
away from central quadruples to (1) after edge integration is at most
\[
 C_N g^{24(V-1)+18}(1+|\log g|).
 \tag{3}
\]
This argument includes holonomies with two coincident eigenvalues.
There is no division by a small gap *inside* that pair.

The identical splitting for four $\mathfrak{su}(3)$ elements in
$1\le\max |X_i|\le2$ gives the same $O(t^{18}(1+|\log t|))$ estimate
without the edge factor. Diagonalize one longest element, whose
traceless spectrum has a uniformly separated line. The remaining
off-block variables are now linear, and the block decomposes into
one scalar and $\mathfrak{su}(2)$. Scale the dyadic shell $[R,2R]$
to unit size, $t=R^{-2}$. Its cost is at most
$C R^{32}R^{-36}(1+\log R)$. Hence
\[
 0<\int_{\mathfrak{su}(3)^4}
     e^{-c\sum_{\mu<\nu}|[X_\mu,X_\nu]|^2}\,dX <\infty
 \quad(c>0). \tag{4}
\]
Fixed powers of the quartic action are allowed by the same absorption.

## 3. The limiting measure at the central orbits

There are $3^4$ central tuples. Multiply a seam of links by the
corresponding center phase to identify each with the identity tuple,
preserving the action, collar, spin and all adjoint coefficients.
In (1) set $h_\mu=\exp(\sqrt g\,Z_\mu)$ after this identification.
In small log charts
$\|[h_\mu,h_\nu]\|\ge c\|[\log h_\mu,\log h_\nu]\|$
for ordinary matrix commutators. Expand each logarithm in powers of
$h-I$ and telescope the commutator through each power. The resulting
two geometric derivative sums converge uniformly in the fixed chart.
For each remaining edge use
$U_e=\exp(gY_e)W_e(h)$. Outside fixed edge charts the bound is
exponential. The rescaled density after removing
$g^{24(V-1)+16}$ has a majorant
\[
 C_N\exp(-c_N[\|Y\|^2+\textstyle\sum|[Z_\mu,Z_\nu]|^2])
\]
by (1), hence is integrable by (4). Haar Jacobians on compact log
charts are bounded and tend to constants. The same reasoning works
with two clovers divided by $g^2$ since their product is bounded by
$C_N S_W$. Any fixed source cofactor and its fixed mass derivatives
are continuous bounded functions after multiplication by the collar,
by finite §§2–6. Thus the following local expansion is justified by
dominated convergence, including those factors.

To identify the limiting quadratic form, the order-$\sqrt g$ edge
logs are closed one-cochains with periods $Z_\mu$ by (1)'s word
construction (the abelianized plaquette at that order is zero).
Subtract an exact gradient by a site gauge change of order $\sqrt g$
to obtain the constant $X_\mu=Z_\mu/N$. Equivalently, each tree-closed
loop has the winding numbers of its chosen representative. At order
$g$ the resulting edge logs are $Y'+B(Z)$, with $Y'$ the original
$Y$ extended by zeros on tree edges and selected winding links.
Here $B(Z)$ is the quadratic Taylor coefficient of the chart and
gauge change. Baker–Campbell–Hausdorff to order two gives
\[
 g^{-1}\log P_{\mu\nu}\longrightarrow
 (dY'+dB)_{\mu\nu}+[X_\mu,X_\nu].
\]
Every constant two-form is orthogonal to every curl by telescoping.
The linear map $Y\mapsto dY'$ is bijective onto the curl space
per colour. Its kernel has zero periods and tree values, hence
vanishes, and the rank of $d$ on edge cochains is
$4V-(V-1)-4=3(V-1)$. Translate the curl integration by $dB$.
Its constant Jacobian cancels after normalization. Thus we get the
product of a standard Gaussian on the curl space and
\[
 d\pi(X)\ \propto\
 \exp\{-\tfrac V2\sum_{\mu<\nu}|[X_\mu,X_\nu]|^2\}\,dX . \tag{5}
\]
Both are nonzero. With the continuous factors evaluated at the central
orbit this dominates (3) by two powers up to the logarithm.
In particular the rescaled vacuum integral has a strictly positive
limit since $w(1)>0$ and the free all-AP Pfaffian is positive.
An order-$\sqrt g$ frame change tends to identity at fixed scaled
coordinates and does not affect this limiting clover expression.

## 4. The contracted clover covariance

The scaled clover is the four-face average of that curl plus the
constant commutator. The cross covariance vanishes by centering the
Gaussian. With $p_\mu=2\pi k_\mu/N$, write $D_\mu(p)=e^{ip_\mu}-1$
and for $P=(\mu,\nu)$ define the row
\[
 B_P(p)=\tfrac14(1+e^{-ip_\mu})(1+e^{-ip_\nu})
                (D_\mu e_\nu^T-D_\nu e_\mu^T).
\]
The orthogonal projection onto curls has Fourier matrix
$d(p)d(p)^*/\sum_\mu|D_\mu|^2$ for nonzero $p$ since exterior
multiplication by $D$ is a scaled isometry on its transverse space.
The clover average supplies the two prefactors. For (5) differentiate
the scaling identity for its integral, proportional to $V^{-32/4}$,
to obtain $\mathbb E_\pi\sum|[X_\mu,X_\nu]|^2=16/V$.
Axis signs and permutations make the per-plane covariance diagonal
and equal. With colour summed the limiting normalized two-clover
kernel in units $g^2$ is therefore
\[
 X^{(3)}_{PQ}(x)=
 \frac8V\sum_{p\ne0}e^{ip\cdot x}
    \frac{B_P(p)B_Q(p)^*}{\sum|D_\mu(p)|^2}
       +\frac{8}{3V}\delta_{PQ}. \tag{6}
\]
The two-row coefficients at these orders use the free AP inverse
in the central frame. Indeed the reference Pfaffian and collar
cancel only after taking the compact integral and its normalized
ratio. Differentiating that ratio in $m$ cancels the derivative of
the same common factor, leaving the derivative of the inverse.
This proves a fixed-box weak-coupling coefficient for the actual
measure, with no uniform saddle approximation as $N$ grows.
