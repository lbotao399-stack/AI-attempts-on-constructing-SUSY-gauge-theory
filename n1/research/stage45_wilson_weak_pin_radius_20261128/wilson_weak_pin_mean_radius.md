# An invariant one-step Majorana source radius for small positive pins

Use the actual one-step ratio-three W5 path average \(Q\) and the
original Wilson–Majorana operator. Keep the physical coarse field
factor \(\sqrt3\) of the [radius test][radius]. Allow an auxiliary
positive Gaussian pin strength \(a\) in the normalized W5 family.
Thus the precision and coarse-to-fine mean in the original physical
field convention are
\[
 M_a(U,m)=D_W(U,m)+aQ_U^\dagger Q_U,\qquad
 B_a(U,m)=\sqrt3\,a M_a(U,m)^{-1}Q_U^\dagger.
\]
For a complex link mark the adjoint symbol denotes the analytic
charge-compatible continuation of the real formula. At real links
\(Q_U\) is a coisometry.

Use the block row norm summing over sites and individual spin
coordinates and taking the Euclidean operator norm on each color
block. This norm is invariant under the local orthogonal adjoint
gauge changes. For all sufficiently small fixed \(a>0\) there exist
positive \(\delta_a,\rho_a,b_a,m_a\) and \(\kappa_a<1\) such that
\(B_a\) has this row bound \(\kappa_a\), including the supported
analytic coefficient sum at Pauli radius \(\rho_a\) and connected
support weight \(e^{b_a |Y|}\), on every real base of intrinsic curvature
at most \(\delta_a\) and \(|m|\le m_a\). It is uniform in compatible volume,
spin seam and holonomy. The underlying positive margin is
\(5\sqrt3/9<1\).

The color norm gives an exact all-degree Grassmann radius estimate
for this actual Gaussian step. The result uses a different admissible
pin and an invariant color norm. It does not establish the original
canonical coordinate criterion at its prescribed pin or admission of
the complete interacting next input.

## The free continuum comparison in the lattice row norm

At identity on the infinite lattice, put \(K_a=(D_0+aI)^{-1}\) with
\(D_0=W+i\sum_\mu\gamma_\mu\sin p_\mu\).
Use the standard chiral spin convention with each gamma row a
single unit-modulus entry. Color is the identity.
Choose a real nonnegative Schwartz function \(\varphi\) with integral
one and Fourier transform \(\chi\) supported strictly inside the
lattice momentum cell and inside a fixed small Euclidean momentum
ball. One can take a normalized squared absolute value of the
inverse transform of a smaller smooth Fourier bump.
Poisson summation gives \(\sum_{x\in\mathbb Z^4}\varphi(x-y)=1\)
for every \(y\). The continuum comparison symbol is
\[
 \widehat C_a(p)
 =\chi(p)\frac{a-i\sum_\mu\gamma_\mu p_\mu}{a^2+|p|^2}.
\]
Its inverse Fourier coefficients are samples of a convolution with
\(\varphi\). If \(Y_a=(-\Delta+a^2)^{-1}\) is the scalar Euclidean
Yukawa kernel, the scalar part is \(a\,\varphi*Y_a\), while each
gamma part is \(-\varphi*\partial_\mu Y_a\). Positivity, radial
decrease and the Gaussian heat representation of \(Y_a\) give
\[
 a^2\int Y_a=1,\qquad
 a\int|\partial_\mu Y_a|=1 .
\]
For the second equality integrate the monotone normal derivative
in \(x_\mu\). The remaining integral is twice the zero value of the
one-dimensional kernel \(e^{-a|s|}/(2a)\).
The nonnegative \(\varphi\) and its periodic sum therefore bound
every spin row of the sampled \(a C_a\) by \(1+4=5\).

The Fourier difference \(K_a-\widehat C_a\) has an absolutely
summable row kernel of size \(O(1+\log(1/a))\).
For a direct proof use smooth dyadic annuli of radius \(r\ge a\),
an inner ball of size \(a\), and the smooth exterior.
On each inner piece its \(j\)-th derivatives cost \(O(r^{-j})\).
Indeed the Wilson symbol differs from \(i\gamma\cdot p\) by \(O(|p|^2)\)
with the corresponding derivative powers, while both inverses
have size \(O((a+|p|)^{-1})\). Apply the inverse-difference identity.
The term \(1-\chi\) is \(O(|p|)\), which gives the same bounds.
Rescaling each piece and integrating by parts six times bounds its
kernel by \(C r^4(1+r|x|)^{-6}\), uniformly summable in four dimensions.
The periodic exterior gives a fixed summable contribution.
The same argument applies to \((1-e^{ip_\mu})K_a(p)\) for each
direction, which also has bounded dyadic amplitude. Thus
\[
 a\|K_a\|_{\rm row}\le5+O(a[1+\log(1/a)]),\qquad
 \|\nabla_\mu K_a\|_{\rm row}\le C[1+\log(1/a)].
 \tag{1}
\]

## From a constant mass to the actual W5 cell pin

On the flat lattice \(P=Q^\dagger Q\) is the average projection within
each ratio-three cell. Each difference produced by \(I-P\) is a
finite sum of at most eight unit neighbor differences within this cell.
Consequently \(\|K_a(I-P)\|_{\rm row}\le C[1+\log(1/a)]\) by (1), by
writing its row entries as the difference from their cell average.
The factorization
\[
 D_0+aP=(D_0+aI)(I-a K_a(I-P))
\]
gives a row-convergent geometric inverse for small positive \(a\).
Every \(Q^\dagger\) entry inside its original coarse cell has block
norm \(1/9\), and each fine row has exactly one such entry.
Thus
\[
 \big\|\sqrt3\,a(D_0+aP)^{-1}Q^\dagger\big\|_{\rm row}
 \le\frac{\sqrt3}{9}\big(5+O(a[1+\log(1/a)])\big).
 \tag{2}
\]
This is strictly below one for small fixed \(a\).

## Uniform covariant transfer of the margin

For arbitrary real gauge links, multiplying a spinor by each of the
orthogonal W5 transports compares all the sites in a cell to its
root. Telescoping along the actual within-cell paths bounds the
squared differences to the root by a fixed multiple of the
covariant bond energy in that cell. Comparing to the average of
these transported values gives the uniform inequality
\[
 \|\psi\|_2^2\le C\big(\langle\psi,W(U)\psi\rangle+
                                  \|Q_U\psi\|_2^2\big).
\]
The antiperiodic seam can be put on a cell boundary.
For \(0<a\le1\), \( |m|\le c a\), the Hermitian part of \(M_a\) is
therefore at least \(c'aI\). Its original spin and block paths have
bounded finite range. Exponential conjugation of those paths
changes the operator norm by \(O(b)\), so the inverse has a
uniform exponential spatial kernel at fixed \(a\).
The same estimate holds on the infinite lattice cover.
It gives uniform weighted row sums for the inverse by the
polynomial count of endpoint labels. For sufficiently small
Pauli coefficient radius, the complete analytic inverse is
obtained by the convergent row-norm geometric series about that
real inverse. Each factor of \(M_a(\zeta)-M_a(0)\) has the
original fixed finite marked support and costs \(O(\rho)\).
At the frozen base, attach each inverse entry to a shortest
connection between its endpoints for this analytic coefficient
estimate. Multiplication connects these paths and marked
supports, and the weight of their union is submultiplicative.

To compare the mean, use the exact flat mean from (2) on the
cover and attach to each entry an oriented adjoint transport
from the coarse root to its fine endpoint along a fixed
shortest coordinate path. Call this comparison kernel
\(\widetilde B_a\). At real links its block row norm is the
flat row norm because every transport is unitary.
At small analytic mark radius and small support exponent
its coefficient norm still differs by an arbitrarily small
amount from that value, using the exponential spatial row
of the fixed-\(a\) flat mean and the path bound
\(e^{C\rho\ell}\) for paths of length \(\ell\).

The residual \(M_a\widetilde B_a-\sqrt3\,a Q^\dagger_U\) has a
flat cancellation in each pair of endpoints. Terms of
\(M_a\widetilde B_a\) use only the original short Wilson and
W5 transports followed by the specified long path. Compare
each to the same path between its endpoints before taking
the flat sum. On the real compact base the difference between
these paths is bounded by \(C\delta(1+\ell)^2\) by filling their
loop on the cover. This uses at most \(C(1+\ell)^2\) fundamental
plaquettes, and exact orthogonal transport of each deficit.
The complex analytic increment of any one path from its real
value has coefficient norm bounded by
\(C\rho(1+\ell)e^{C\rho(1+\ell)}\). This bound compares the
actual path directly to its real base, so the filling area
does not occur in the analytic exponent. Its declared
analytic support uses the actual paths and endpoints.
The mass term adds at most \(C_a|m|\) after weighting.
Summing the resulting exponentially localized residual gives
\(C_a(\delta+\rho+|m|)\) in the same supported row algebra.
Multiplying by the actual inverse proves
\[
 B_a=\widetilde B_a-
 M_a^{-1}(M_a\widetilde B_a-\sqrt3\,a Q_U^\dagger).
\]
Choose the small real curvature, complex radius and mass margin
at fixed \(a\) to retain a strict margin below one.
Periodizing the absolutely summable cover kernels gives the
finite-period maps, including any spin signs on winding terms.
The row bounds survive summation of those terms. Nontrivial
gauge holonomies are already in the covariant transports.
These are analytic support bounds at a fixed real base. No
compact large-field cluster estimate is inferred from assigning
a connecting support to a frozen numerical coefficient.

## A gauge-invariant Grassmann norm and its all-degree bound

Group each site and spin coordinate into its three-dimensional color
space. For an occupation pattern \(r_x\in\{0,1,2,3\}\) in these groups,
take the projective tensor norm of its coefficient in
\(\bigotimes_x\Lambda^{r_x}\mathbb C^3\), using the Euclidean exterior
norm on each group. Sum over occupations with radius weight
\(h^{\sum_x r_x}\). Include supported analytic coefficient weights and
the fixed exterior source radii multiplicatively. Every local exterior
form in dimension three is decomposable. Its wedge with another form
has norm at most the product of the two norms, by the exterior Gram
formula. Therefore this grouped polynomial norm is submultiplicative.
Local adjoint changes of color frame act by isometries.
Linear mean substitution with the color block row bound just proved
costs \(\kappa_a h\) for each linear factor in an input monomial.
For comparison the grouped norm at radius \(h\) is bounded by the
canonical coefficient sum at that radius, and the canonical sum at
\(h\) is bounded by the grouped norm at \(\sqrt3 h\), by the ordinary
\(\ell^1\) to Euclidean bound on the three color coordinates.

Let \(\Lambda\) bound the supported, weighted color block row sum of
the actual skew marked covariance \(M_a^{-1}C^{-1}\). It is finite
uniformly by the same fixed-\(a\) inverse argument. In a projective
decomposition of one input coefficient, choose an orthonormal color
list within each group and factor out its norm. A subcollection of
\(k\) such factors integrated by the normalized Gaussian has a
\(k\times k\) skew covariance. Its entry norms form a symmetric
nonnegative matrix \(S\) with zero diagonal and row sums bounded by
\(3\Lambda\), since there are at most three input vectors per fine
site and spin group. The full supported coefficient norm of the
Pfaffian is at most \(\operatorname{haf}(S)\), by submultiplicativity
on the actual union of covariance and coefficient supports.

For a symmetric nonnegative matrix with zero diagonal,
\[
 \operatorname{haf}(S)^2\le\operatorname{per}(S)
 \le\prod_i\sum_j S_{ij}.
\]
To see the first inequality, superimpose the two perfect matchings
of an ordered pair. Each connected component is a doubled edge or
an even cycle. A doubled edge gives one permutation cycle of length
two. On each longer cycle the two alternating assignments of the
matchings account for the two cyclic orientations in the permanent,
with the same product of symmetric edge weights. Other permutation
terms are nonnegative. The second inequality simply removes the
distinct-column restriction. This proves a complete covariance
attachment cost at most \((3\Lambda)^{k/2}\), including supported
analytic coefficients, without summing a factorial budget.

If the complete original source shift has row bound \(H_\eta\) at
its stipulated source radii, then the normalized Gaussian transform
of an input of Majorana degree \(n\) costs at most
\[
 \big(\sqrt{3\Lambda}+\kappa_a h+H_\eta\big)^n
\]
times its grouped coefficient norm without radius weights.
Indeed expand every linear factor into its fluctuation, retained mean,
and original shift. Use the displayed Pfaffian bound on every even
fluctuation subset and retain all resulting source degrees.
Taking the infimum in the input projective decomposition gives the
bound for an arbitrary polynomial. Thus one radius
\(h\ge (\sqrt{3\Lambda}+H_\eta)/(1-\kappa_a)\) suffices for this
Gaussian substitution when both input and retained fermions use the
grouped norm. All physical Majorana normalization factors in the
step remain as displayed. If one instead uses the unrescaled auxiliary
field convention, the \(\sqrt3\) is absent in the mean and an additional
\(\sqrt3\) change to an arbitrary canonical color frame still gives
the same limiting upper bound \(5\sqrt3/9\). That convention alone
does not give the physical source rescaling.

The proof gives a radius mechanism for the adjustable-pin Gaussian
family and all its coefficient marks in the fixed intrinsic chart.
It leaves the complete generated interaction, the handling of
rough field input polynomials in the new norm, and the physical
signed normalization for the next step open.

[radius]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage45_interface_20261124/background/exact_next_input_bounds.md
