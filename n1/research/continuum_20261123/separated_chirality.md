# A lifted adjoint bundle and exact separated chiral selection

This note proves two finite-cutoff facts for the native four-dimensional
SU(2) regulator: its reconstructed adjoint bundle lifts to SU(2) after an
explicit further restriction of the fundamental plaquette bound, and its
separated Majorana correlators obey the ordinary chiral $\mathbb Z_4$
selection rule. No continuum-limit assertion is made.

## 1. Explicit comparison of the two reconstructed bundles

Let $\delta$ bound the fundamental plaquette operator norm:

$$
\|1-U(p)\|<\delta,\qquad 0<\delta\le\frac1{200000}.
\tag{1}
$$

The threshold must also satisfy the native curvature/locality conditions.
In the repository's fundamental domain one can take
$\delta=\varepsilon/2$. The following calculation uses exactly the
weights, coordinate-order path average, polar normalization and local
frames in Craig's Appendix A, equations (137)–(150). It adds a comparison
between two applications of that construction.
[Craig, arXiv:2610.09093, Appendix A](https://arxiv.org/html/2610.09093v1#A1).

Apply it first to the embedded links
$\operatorname{diag}(U,1,1,1)$, and second to
$\operatorname{diag}(\operatorname{Ad}U,1,1)$. The first nontrivial
block gives a complex rank-two bundle; the second gives the native real
rank-three bundle. The trivial blocks split throughout every operation.

### Exact structure of the blocks

Fundamental SU(2) matrices commute with the fixed quaternionic
antiunitary on $\mathbb C^2$. Real weighted path averages, their polar
normalizations, spectral subspaces and normalized local frames preserve
this structure. A quaternionic-linear unitary transformation of complex
dimension two lies in SU(2). Thus the first bundle has actual SU(2)
transition functions. In the second construction every matrix is real.
Its polar factors have positive determinant because they remain in a
norm ball of radius less than one about an SO(3) path product. The local
transition matrices likewise lie in SO(3), by the estimates below.

Consequently the determinant phase correction in Craig's embedded
SU(5) construction is exactly the identity in both cases. It does not mix
the nontrivial block with the trivial blocks. This is why one may use the
unmodified quaternionic and real local frames in the comparison.

### From plaquettes to short transporters

Every coordinate-order path in a local comparison box has at most twelve
links. Any two of the twenty-four orders differ by at most six swaps of
coordinate runs, each sweeping at most nine plaquettes. Their fundamental
transport products differ in norm by at most $54\delta$.

For a matrix within norm $h<1$ of a unitary matrix, all singular values
lie in $[1-h,1+h]$; the matrix differs from its polar unitary by at
most $h$. The polar unitary therefore differs from the original
unitary comparison matrix by at most $2h$. No unproved condition-number
estimate is being used.

Write $u^{\rm fund}_{ij}$ and $u^{\rm adj}_{ij}$ for the normalized
short transporters from vertex $j$ to vertex $i$. For any one of
the original path products $P_{ij}$, this proves

$$
\begin{aligned}
\|u^{\rm fund}_{ij}-P_{ij}\|&\le108\delta,\\
\|u^{\rm adj}_{ij}-\operatorname{Ad}P_{ij}\|&\le216\delta,\\
\|u^{\rm adj}_{ij}-\operatorname{Ad}u^{\rm fund}_{ij}\|
 &\le432\delta.
\end{aligned}
\tag{2}
$$

The second and third estimates use
$\|\operatorname{Ad}U-\operatorname{Ad}V\|\le2\|U-V\|$, obtained
by subtracting $UXU^{-1}$ and $VXV^{-1}$ in the invariant matrix
norm on traceless matrices.

The closed path comparing three such transporters has at most thirty-six
links. Sorting its steps requires at most $\binom{36}{2}=630$
plaquette exchanges. After sorting, each one-dimensional closed walk
cancels. Including all three polar-normalization errors gives

$$
\begin{aligned}
\|u^{\rm fund}_{ij}-u^{\rm fund}_{ik}u^{\rm fund}_{kj}\|
 &\le(630+3\cdot108)\delta=954\delta,\\
\|u^{\rm adj}_{ij}-u^{\rm adj}_{ik}u^{\rm adj}_{kj}\|
 &\le(2\cdot630+3\cdot216)\delta=1908\delta.
\end{aligned}
\tag{3}
$$

### From short transporters to actual transition functions

For either block, denote its bound in (3) by $\kappa$. Craig's
weighted matrix differs by at most $\kappa$ from the rank-two or
rank-three anchor subspace operator. This norm estimate uses
$\sum_j\rho_j=1$ and is independent of the number of vertices.
On the complex contour of radius $1/2$ about one, the resolvent
identity bounds the difference of the selected spectral-subspace
operators by

$$
e\le\frac{\kappa}{1/2-\kappa}\le4\kappa.
\tag{4}
$$

Here $e$ is a bound, not an additional field. Equation (1) gives
$\kappa\le1908/200000<1/32$, so $e<1/8$.
Normalize the image of each anchor isometry exactly as in equation (149)
of the source. The Gram eigenvalues lie between $1-e$ and one. The
normalized frame differs from its anchor isometry by at most

$$
\frac{1+e}{\sqrt{1-e}}-1\le3e,
\qquad 0\le e\le\frac18.
\tag{5}
$$

Squaring the positive sides of (5) reduces it to
$e(3+2e-9e^2)\ge0$. For two overlapping charts, replacing the two
frames costs at most $6e$. The inner product of the two anchor
isometries differs from their short transporter by at most $\kappa$.
Thus the actual transition matrices obey

$$
\begin{aligned}
\|t^{\rm fund}_{ij}-u^{\rm fund}_{ij}\|
 &\le25\cdot954\delta=23850\delta,\\
\|t^{\rm adj}_{ij}-u^{\rm adj}_{ij}\|
 &\le25\cdot1908\delta=47700\delta.
\end{aligned}
\tag{6}
$$

The real second transition is unitary and within norm less than one of an
SO(3) matrix, hence has determinant positive. This completes the
determinant assertion used above without circularity.

Combining (2) and (6) gives the uniform actual-cocycle comparison

$$
\begin{aligned}
\|t^{\rm adj}_{ij}-\operatorname{Ad}t^{\rm fund}_{ij}\|
&\le(47700+432+2\cdot23850)\delta\\
&=95832\delta\le\frac{11979}{25000}<\frac12.
\end{aligned}
\tag{7}
$$

### The bundle isomorphism, with its orientation checked

Transitions map coordinates from chart $j$ to chart $i$, so
$t_{ij}t_{jk}=t_{ik}$. Define the real fiber map in chart $i$ by

$$
M_i=\sum_j\rho_j\,t^{\rm adj}_{ij}
                  \bigl(\operatorname{Ad}t^{\rm fund}_{ij}\bigr)^{-1}.
\tag{8}
$$

Every summand with nonzero weight is defined on the relevant overlap;
the weights extend smoothly by zero. By (7),

$$
\|M_i-1\|\le\frac{11979}{25000},\qquad
M_i^TM_i\ge\left(\frac{13021}{25000}\right)^2 1.
\tag{9}
$$

The cocycle identities give, without a commutativity assumption,

$$
\begin{aligned}
M_i\operatorname{Ad}t^{\rm fund}_{ik}
 &=\sum_j\rho_j t^{\rm adj}_{ij}
                       \operatorname{Ad}t^{\rm fund}_{jk}\\
 &=t^{\rm adj}_{ik}M_k.
\end{aligned}
\tag{10}
$$

Therefore the nonsingular maps $M_i$ glue to a global bundle
isomorphism. Their polar factors
$M_i(M_i^TM_i)^{-1/2}$ obey the same intertwining identity because
both transition systems are orthogonal. The path
$1+s(M_i-1)$, $0\le s\le1$, is nonsingular by (9), so its
determinant never changes sign. The polar factors are orientation
preserving. All steps are periodic and equivariant, and the bounded local
overlap estimates are independent of lattice volume.

This proves that the **native reconstructed real adjoint bundle is
isomorphic to the adjoint of the reconstructed fundamental SU(2)
bundle** on the strengthened domain (1). The two connections need not
be equal; equality of their underlying bundles is sufficient for the
Dirac index.

## 2. The index is divisible by four

In the fundamental and adjoint representations the quadratic color traces
have the exact ratio

$$
\operatorname{tr}_{\rm adj}(T^iT^j)
 =2\delta^{ij}
 =4\operatorname{tr}_{\rm fund}(T^iT^j).
\tag{11}
$$

On the flat spin four-torus the gravitational factor in the Dirac index
has no degree-four contribution. The
[Atiyah–Singer index theorem](https://annals.math.princeton.edu/1968/87-3/p05)
and (11) therefore give

$$
\operatorname{ind}(\not D_{\rm adj})
  =4\operatorname{ind}(\not D_{\rm fund})\in4\mathbb Z.
\tag{12}
$$

The overall chirality convention changes both signs together. The
native cell-block zero-mode isomorphism preserves chirality, hence

$$
\boxed{\operatorname{ind}(D_{\rm native})\in4\mathbb Z.}
\tag{13}
$$

Real-representation antiunitarity alone would only imply evenness. The
lift established above supplies the extra factor of two.

## 3. Exact chiral selection without dividing by a Pfaffian

Use unit lattice spacing. The native Majorana kernel obeys

$$
\gamma_5D+D\gamma_5=D\gamma_5D,\qquad (CD)^T=-CD.
$$

The full transpose includes spin, color and position. Direct multiplication
gives

$$
[\gamma_5(1-D/2)]^TCD+CD\gamma_5(1-D/2)=0.
\tag{14}
$$

Fix the gauge configuration and integrate over the Grassmann variables
without normalization. The linear infinitesimal change of variables
generated by $\gamma_5(1-D/2)$ preserves the action. Its Berezin
Jacobian is $\exp[-t\operatorname{Tr}(\gamma_5(1-D/2))]$; the trace
equals $\operatorname{ind}D$.
Consequently, for any polynomial insertion,

$$
\int\!\mathrm d\chi\,e^{-\chi^TCD\chi/2}
  \delta_{\gamma_5(1-D/2)}\mathcal O
 =\operatorname{ind}(D)
  \int\!\mathrm d\chi\,e^{-\chi^TCD\chi/2}\mathcal O.
\tag{15}
$$

The derivation $\delta$ replaces each gluino by the displayed matrix
times that gluino. Its parameter here has no imaginary unit. Grassmann
integration by parts also gives, for the combined site/color/spin index
$i$,

$$
\int\!\mathrm d\chi\,e^{-\chi^TCD\chi/2}(CD\chi)_i\mathcal P
 =\int\!\mathrm d\chi\,e^{-\chi^TCD\chi/2}
                     \frac{\partial\mathcal P}{\partial\chi_i}.
\tag{16}
$$

This uses a left Grassmann derivative and is valid when the kinetic
matrix is singular.

Now assume $\mathcal O$ has at most one gluino at each site. Gauge-link
coefficients are unrestricted. The difference between the derivations
$\delta_{\gamma_5}$ and $\delta_{\gamma_5(1-D/2)}$ contains
$D\chi$ at the site of the replaced gluino. The remaining factors
contain no gluino at that site, and $C$ is site-local. Equation (16)
therefore sets each difference term to zero.

Repeated ordinary $\gamma_5$ variations preserve this distinct-site
property. Exponentiating the exact identity gives

$$
\begin{aligned}
&\int\!\mathrm d\chi\,e^{-\chi^TCD\chi/2}
     \mathcal O(e^{\mathrm i\alpha\gamma_5}\chi,U)\\
&\qquad=e^{\mathrm i\alpha\operatorname{ind}(D)}
  \int\!\mathrm d\chi\,e^{-\chi^TCD\chi/2}\mathcal O(\chi,U).
\end{aligned}
\tag{17}
$$

By (13), the multiplier is one at $\alpha=\pi/2$. Thus the ordinary
order-four chiral rotation is an **exact symmetry of all separated-site
fermion correlators**. Gauge integration preserves the identity for any
gauge weight, including a smooth compactly supported weight. The proof
does not discard topological sectors with zero vacuum Pfaffian: the
fermionic insertion can saturate their zero modes.

## 4. Necessary qualifications and exact replay

The symmetric bare-field generator itself need not define an order-four
map. Indeed

$$
[\gamma_5(1-D/2)]^2=1-D^\dagger D/4.
$$

At free one-axis momentum $2\pi/3$ this square is $1/4$; the
fourth power of its angle-$\pi/2$ exponential is $-1$.
Equation (17) proves the ordinary separated-correlator symmetry despite
that fact.

Coincident gluinos produce contact terms in (16). The existence and
uniform control of renormalized coincidence limits remain separate
analytic questions. The finite group symmetry can be respected when
extending already existing separated distributions by averaging their
extensions over the four transformations.

[chiral_selection.py](chiral_selection.py) checks 625 separated
monomials in each of two singular finite Ginsparg-Wilson models. Their
indices are four and two, and both vacuum Berezin integrals vanish.
The index-four example has a nonzero separated four-gluino integral
$-16$. A coincident six-gluino example has integral $8$, ordinary
axial charge two, exact axial charge four, and contact correction $16$.
The index-two example has twelve nonzero separated monomials odd under
the ordinary order-four rotation. This confirms the necessity of the
four-divisibility and distinct-site hypotheses. The finite models test
the algebra; the geometric proof in Section 1 supplies the native
bundle input.

[lift_certificate.py](lift_certificate.py) replays all rational constants
in the bundle comparison and checks the orientation of (10) on
noncommuting exact rational SO(3) cocycles. The proof of bundle
isomorphism is the argument above, not an extrapolation from those
finite examples.
