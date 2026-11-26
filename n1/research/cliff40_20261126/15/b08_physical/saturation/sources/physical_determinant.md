# The complete Wilson fine determinant in an all-order local coefficient norm

**24 November 2026. C03 proof packet for independent review.**

Use the complete Wilson physical block, compact gauge domain and mass
interval in [gap_and_locality.md](gap_and_locality.md). Its constants
are \(M=2592\), \(R_0=1/(1024M)\), and
\(\lambda=1/(512M)\). All transposes include site, spin and color.

## 1. The exact scalar factor and its orientation

The Majorana relations give
\[
D_W^TC=CD_W,\qquad L^TC=CL,\qquad
L^\dagger=\gamma_5L\gamma_5.
\]
Thus \(CL\) is skew and \(\det L\) is real. Every eigenvalue of \(L\)
has real part at least \(1/M\); real eigenvalues are positive and
nonreal eigenvalues pair by complex conjugation. Hence \(\det L>0\).
Along the line from \(L\) to the identity, these properties persist.
The normalized oriented Pfaffian is consequently positive:

$$
\mathcal W_f(U,m)=\frac{\operatorname{Pf}(CL)}{\operatorname{Pf}C}
=\exp\left[\frac12\operatorname{Tr}\operatorname{Log}L\right]>0.
\tag{1}
$$

The logarithm uses the branch in the open right half-plane.
There is no sign choice depending on the gauge field.
This statement concerns the fine lifted factor. It makes no
positivity assertion for the unlifted physical Wilson Pfaffian.

With the input convention \(\mathrm d\psi/\operatorname{Pf}C\),
the exact fine integration has scalar multiplier

$$
\frac{\mathcal W_f(U,m)}{\operatorname{Pf}(3C_{\mathrm{coarse}})}.
\tag{2}
$$

The original hopping partition carries the additional constant
\((2\kappa)^{6V}\), as fixed in the preceding note. No counterterm
is removed from (1). This finite-matrix scheme has no heat or
proper-time subtraction. Vacuum, mass, gauge and every other
generated link vertex remain in the full logarithm.

Equation (2) is the output density relative to canonical
\(\mathrm d\chi\). Relative to
\(\mathrm d_C\chi=\mathrm d\chi/\operatorname{Pf}C_{\mathrm{coarse}}\),
the same multiplier is \(3^{-6V_c}\mathcal W_f\).
This is the oriented-measure convention used by the joint
Wilson blocking theorem.

Since \(\|L\|<10<M\) and its least singular value is at least \(1/M\),

$$
-6V\log M\le\log\mathcal W_f\le6V\log10.
\tag{3}
$$

The extensive scalar is thus explicit. It is not discarded to
claim a bound on a normalized physical source ratio.

## 2. A coefficient algebra that records all gauge arguments

Choose an arbitrary original compact gauge configuration as chart
center. Write its exponential link variables in the three
orthonormal Pauli directions. Each adjoint generator has operator
norm one. For a matrix kernel \(A(z)\), let \(A_\alpha(x,y)\)
be its full Taylor coefficient for a multi-index \(\alpha\) of
these commuting variables. Repeated links and directions are
included. These are coefficient definitions; no spinor component
is restricted.

Let \(\tau(x,y,\operatorname{supp}\alpha)\) be the length of the
shortest connected lattice network containing the two endpoints
and the midpoints of every link appearing in \(\alpha\).
Its edges use fine graph distance, with half-edge positions allowed.
For positive \(r,a\), use

$$
\|A\|_{r,a}
=\sup_x\sum_y\sum_\alpha
\|A_\alpha(x,y)\|\,
r^{|\alpha|}
e^{a\tau(x,y,\operatorname{supp}\alpha)}.
\tag{4}
$$

The matrix norm in (4) is the operator norm on the entire spin/color
fiber. The same definition applies to kernels between fine sites
and coarse roots. Concatenating the two connected networks at
their common matrix-product endpoint proves

$$
\|AB\|_{r,a}\le\|A\|_{r,a}\|B\|_{r,a}.                     \tag{5}
$$

Thus this norm keeps the gauge dependence of every Taylor degree,
not just the distance between the two fermion endpoints.

Choose

$$
a=\lambda/8,\qquad
K=4M\left(\frac{1+e^{-(\lambda-a)}}{1-e^{-(\lambda-a)}}\right)^4.
\tag{6}
$$

The inverse estimate in the preceding note gives
\(\|G(0)\|_{0,a}\le K\).
All infinite-lattice sums in (6) dominate their periodic versions.

## 3. Actual nonlinear local vertices and a common radius

Put \(\Delta L(z)=L(z)-L(0)\).
A Wilson hopping term has one link factor.
Every averaging-product matrix entry is a sum of paths with
at most sixteen link factors, supported in one 81-site cell.
The exact matrix exponential series gives

$$
\|\Delta L\|_{r,a}
\le e^{8a}
\left[8(e^{3R}-1)+(e^{48R}-1)\right],
\qquad R=re^{16a}.
\tag{7}
$$

To verify the weight in this inequality, the endpoints of an
averaging-product entry are at distance at most eight.
Every link of a degree-\(n\) coefficient is in that same cell,
so its connected network length is at most \(8+16n\).
For hopping entries the same bound is larger than necessary.
The factor three counts all three link coordinates; the factor
48 is sixteen path positions times those three coordinates.
The \(1/81\) coefficients in \(Q^\sharp Q\) sum to one in
each site row. Thus (7) includes every nonlinear transport term.

If \(48R\le1/2\), then

$$
\|\Delta L\|_{r,a}\le144e^{8a}R.                          \tag{8}
$$

Fix one positive common radius

$$
\rho=e^{-16a}\min\left\{
\frac{R_0}{16},\frac1{384},
\frac1{4608e^{8a}K}\right\}.
\tag{9}
$$

For \(r=4\rho\), equations (8)--(9) give
\[
q:=K\|\Delta L\|_{4\rho,a}\le1/8.
\]
The complete inverse therefore converges in the same coefficient
algebra:

$$
G(z)=G(0)\sum_{n=0}^{\infty}[-\Delta L(z)G(0)]^n,
\qquad
\boxed{\|G\|_{4\rho,a}\le\frac{8K}{7}.}
\tag{10}
$$

The coordinate polydisc in (9) also lies strictly within (12) of
the gap note: its complete complex Pauli vector at each link has
norm at most \(12\rho<R_0\).
This is one common radius for the determinant and source modules,
uniform about every real compact gauge field and every stated mass.

## 4. Every determinant vertex, including coincident low degrees

Write \(F=\log\mathcal W_f\). The exact response is

$$
\partial_{e,b}F(z)=\frac12
\operatorname{Tr}\left[G(z)\partial_{e,b}L(z)\right],
\tag{11}
$$

where \(b\) specifies one of the three full Lie-algebra directions.
The derivative is the commuting exponential-coordinate derivative.
The differentiated kernel is supported in at most 82 sites.
Its Taylor coefficients, with the differentiated link included
in the connected network, satisfy the sufficient row bound

$$
\|\partial_{e,b}L\|_{4\rho,a;\,e}
\le W,\qquad W=36e^{32a}.
\tag{12}
$$

Indeed the hopping derivative costs at most \(2e^{3R}\).
Differentiating a sixteen-factor averaging path costs at most
\(16e^{48R}\). The extra root/network factor is bounded by
\(e^{32a}\), and \(48R\le1/2\) makes their sum less than 36.
Both end supports and every further link derivative are included.

For a trace in (11), sum the first site over its at most 82
possibilities, the second site by (10), and use the fiber dimension
twelve. Joining the two coefficient networks at their endpoints
gives

$$
\boxed{
\sum_\alpha(4\rho)^{|\alpha|}
e^{a\tau(e,\operatorname{supp}\alpha)}
\left|[z^\alpha]\partial_{e,b}F\right|
\le A,\qquad
A=492\,\frac{8K}{7}\,W .
}
\tag{13}
$$

There is no factor of total volume. Taking a full unit
Lie-algebra direction costs at most an additional factor three
in this coefficient norm.

Equation (13) is an all-order rooted analytic bound. In particular
it includes every linear, quadratic, cubic and quartic link vertex,
coincident insertions, and all higher remainders. It is stronger
than a bound at a fixed derivative order with a shrinking spatial
decay exponent.

The actual complete first four degrees can equivalently be computed
from the convergent finite-matrix identity

$$
F(z)-F(0)=
\frac12\operatorname{Tr}\sum_{n=1}^{\infty}
\frac{(-1)^{n+1}}n[G(0)\Delta L(z)]^n.
\tag{14}
$$

Extracting degrees one through four in (14) includes the
corresponding nonlinear degrees of \(\Delta L\), and therefore
of \(Q\). Replacing those vertices by powers of only the first
derivative of \(D_W\) would be incorrect.

Here are those four vertices explicitly. Let \(L_r\) denote
the complete homogeneous degree-\(r\) part of \(L(z)\), and
let \(F_r\) denote that part of \(F(z)-F(0)\). In the next
display every \(G\) means \(G(0)\); cyclicity of the finite
trace combines precisely the cyclically equivalent words:

\[
\begin{aligned}
F_1&=\tfrac12\operatorname{Tr}(GL_1),\\
F_2&=\tfrac12\operatorname{Tr}
 [GL_2-\tfrac12GL_1GL_1],\\
F_3&=\tfrac12\operatorname{Tr}
 [GL_3-GL_1GL_2+\tfrac13GL_1GL_1GL_1],\\
F_4&=\tfrac12\operatorname{Tr}
 [GL_4-GL_1GL_3-\tfrac12GL_2GL_2
                  +GL_1GL_1GL_2-\tfrac14GL_1GL_1GL_1GL_1].
\end{aligned}
\tag{14a}
\]

These are full nonlinear link vertices. To specify their input
coefficients without freezing the average, write \(Q_r\),
\(Q_r^\sharp\), and \((D_W)_r\) for the corresponding
homogeneous coefficients of the actual path operators. Then,
for each of the four displayed values of \(r\),

\[
L_r=(D_W)_r+\sum_{s=0}^r Q_s^\sharp Q_{r-s}.
\tag{14b}
\]

For an ordered path, the degree-\(r\) coefficient is the sum
over all nonnegative factor degrees adding to \(r\), preserving
their path order. A forward adjoint factor contributes
\((\operatorname{ad}z_e)^r\operatorname{Ad}(U_e)/r!\);
a backward factor contributes
\(\operatorname{Ad}(U_e)^{-1}(-\operatorname{ad}z_e)^r/r!\).
The factors \(1/9\) in \(Q\), both Wilson hopping spin matrices,
and every temporal seam sign remain in these coefficients.
Equations (14a)--(14b) therefore specify every mixed and repeated
link derivative through degree four, including every derivative
of both averages and every local coincident term.

There is an explicit local remainder. The exact decomposition

$$
F(z)-F(0)=
\sum_{e,b}z_{e,b}\int_0^1\partial_{e,b}F(tz)\,\mathrm dt
\tag{15}
$$

assigns each contribution a differentiated-link root.
If every coordinate has modulus at most \(h\le\rho\), the part
above total link degree four has rooted coefficient bound

$$
\boxed{
3A\,h\left(\frac{h}{4\rho}\right)^4.
}
\tag{16}
$$

To prove it, retain only degrees at least four in the derivative
series (13), and multiply by the one external coordinate in
(15). All corresponding integrated coefficients are bounded
by the same majorant. The same common-radius series supplies
any further fixed derivative needed in a subsequent finite step.

## 5. Scope of the completed determinant statement

This is the complete fine determinant of the stated Wilson block.
Its normalization (1)--(3), all nonlinear low-degree vertices,
all-order rooted norm and controlled remainder are specified.
There is no heat subtraction to import from the native route.
All actual compact real fields have the same analytic neighborhood.

The theorem does not bound the retained physical Pfaffian away
from zero, remove generated higher fermion terms, prove a critical
mass, or integrate the remaining fluctuating gauge field. Those
claims are not part of C03 and receive no credit here.
