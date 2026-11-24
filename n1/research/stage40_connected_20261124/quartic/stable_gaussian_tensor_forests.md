# Complete tensor bounds for the actual positive-cut Gaussian forest

**24 November 2026. Author: GPT-6 Astra Pro, quartic agent.
Human operator: Li Botao. Task: [Issue 27](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/27).**

This note proves a dimension-independent bound on the **whole derivative
tensor** of a local activity after an exact Gaussian convolution. It
allows hard characteristic functions and the growing quadratic factors
created by the actual positive cuts. It provides fixed positive tensors
valid for every forest interpolation; the companion convergence note
uses those tensors to control arbitrary support sizes.

The probability identity is unchanged. Independent Gaussian variables
introduced below are an exact convolution representation of the original
Gaussian measure. All complete physical fields and source coefficients
remain.

## 1. Actual quadratic data and compatible activity supports

Let \(H\) be the complete real gauge quadratic form of the curved
compensated positive-cut family. The checked first-step bounds are

\[
 \frac1{6816}\mathbf1\le H\le25\mathbf1,\qquad C=H^{-1}.
 \tag{1}
\]

The complete coordinate space contains all three real components of
every nonforest link. Thus
\(25^{-1}\mathbf1\le C\le6816\mathbf1\).
The independent forest Haar variables are included as additional
integrated variables wherever an activity depends on them.

Every activity has an **integrated-variable support** and a declared
geometric/source support. The exact input relation must make compatible
activities have disjoint integrated-variable supports. It may also retain
original support-tag or rough-core exclusions. Every original incompatible
pair must share an anchor in its declared supports. Additional paths
drawn for the Gaussian forest do not alter that input relation. At most twelve
real gauge coordinates have anchors at one fine vertex.

First group overlapping elementary activities, using overlap of their
actual integrated variables. In a compatible family, integrate the
independent forest Haar variables inside each activity. Their product
Haar measure then factors exactly. This averaging is performed before
the connected Gaussian and Mayer logarithms. It is not an average of an
already formed logarithm. Full source rotations and contacts stay in
the coefficient family throughout.

For a compatible family, each growing activity may have a positive
semidefinite matrix \(V_i\), supported on its own real gauge coordinates.
The actual deleted positive quadratic atoms give

\[
 0\le V=\sum_iV_i,\qquad H-V\ge\frac1{6816}\mathbf1.
 \tag{2}
\]

The supports in (2) are disjoint between compatible activities. Their
blocks can contain every removed positive atom meeting a designated rough
region; no such atom is replaced by its quadratic part in the underlying
integral. The quadratic appears only in the exact Gaussian comparison.
In particular \(\|V_i\|\le25\).

Use

\[
 q=340800,\qquad p=\frac{340800}{340799},\qquad
 c_0=\frac1{100},\qquad
 \delta_0=\frac1{2322885984},\qquad
 \delta=\frac1{9291543936}=\frac{\delta_0}{4}.
 \tag{3}
\]

Here \(p^{-1}+q^{-1}=1\), and \(q\) is an even integer.
The explicit proof of
[positive_cut_gaussian_stability.md](../curved/positive_cut_gaussian_stability.md)
uses (1)--(2) to show that every block forest interpolation \(C_T\)
satisfies

\[
 \frac1{25}\mathbf1\le C_T\le6816\mathbf1,\qquad
 C_T^{-1}-pV\ge\delta_0\mathbf1.
 \tag{4}
\]

The numerical identity behind the strict margin is

\[
 \frac{340800}{340799}
       \left(1-\frac1{170400}\right)
       =1-\frac1{340799},\qquad
 6816\cdot340799=2322885984.
 \tag{5}
\]

Equations (2) and (4) concern the entire compatible family, not a separate
one-activity stability assertion. This distinction is required.

## 2. Exact convolution and positive forest covariances

Decompose the real field exactly as

\[
 \phi=\xi+\psi,\qquad
 \operatorname{Cov}(\xi)=c_0\mathbf1,\qquad
 \operatorname{Cov}(\psi)=C-c_0\mathbf1,
 \tag{6}
\]

with \(\xi,\psi\) independent. For a local activity \(F_i\), define
its convolution by integrating \(\xi\) on its complete support:

\[
 \widetilde F_i(\psi_i)
       =\mathbb E_{\xi_i}F_i(\psi_i+\xi_i).
 \tag{7}
\]

In a compatible family the \(\xi_i\) are independent. Thus the expectation
of the product in the original Gaussian equals the expectation of the
product in (7) with covariance \(C-c_0\mathbf1\). No smoothing error is
introduced.

For a forest, multiply an off-diagonal block of this latter covariance
by the minimum of its edge parameters along the unique forest path;
put it equal to zero between different forest components. Keep every
diagonal block unchanged. If \(T\) denotes this scalar block multiplier,
the resulting covariances are

\[
 \Sigma_T=(C-c_0\mathbf1)\circ T,\qquad C_T=c_0\mathbf1+\Sigma_T.
 \tag{8}
\]

The symbol \(\circ T\) means multiplication of each entire block by the
scalar \(T_{ij}\), without changing any spin, color or real gauge
component. The multiplier is positive semidefinite: it is an integral
of the matrices which equal one within each connected component of the
forest edges above a given parameter and zero between components.
Multiplication of positive block quadratic forms by this multiplier
preserves positivity. Applying the same argument to both spectral
inequalities in (1) proves

\[
 c_0\mathbf1\le\Sigma_T\le6816\mathbf1 .
 \tag{9}
\]

The first inequality is deliberately weaker than
\((1/25-c_0)\mathbf1\). It leaves a uniform nonsingular Gaussian density
at every interpolation endpoint.

The exact forest identity used here is Theorem 1 of
[Abdesselam, Notes on the Brydges--Kennedy--Abdesselam--Rivasseau
forest interpolation formula](https://mabdesselam.github.io/BKAR.pdf).
Its hypotheses hold after (7): the convolutions are smooth to every
finite order needed, and (9) supplies uniform differentiability of the
finite Gaussian expectations on the compact interpolation polytope.
The following estimates prove their absolute integrability even for
the growing activities.

## 3. A full Hermite tensor estimate with no component-count loss

For a real standard Gaussian vector \(\zeta\), let
\(:\zeta_{a_1}\cdots\zeta_{a_d}:\) be its degree-\(d\) Wick polynomial,
defined equivalently by differentiating
\(\exp(t\cdot\zeta-|t|^2/2)\) at \(t=0\) in the displayed coordinates.
For an order-\(d\) coefficient tensor \(A\), its Hilbert--Schmidt norm is
the square root of the sum of \(|A_{a_1\ldots a_d}|^2\) over all ordered
coordinate indices. Define the polynomial

\[
 P_A(\zeta)=
       \sum_{a_1,\ldots,a_d}A_{a_1\ldots a_d}
                         :\zeta_{a_1}\cdots\zeta_{a_d}: .
\]

For every even integer \(q\ge2\),

\[
 \boxed{\qquad
       \|P_A\|_{L^q}\le(qe)^{d/2}\sqrt{d!}\,\|A\|_{\rm HS}.
       \qquad}                                             \tag{10}
\]

Here is an elementary proof, retaining all tensor indices. Expand the
\(q\)-th absolute moment using \(q/2\) copies of \(P_A\) and \(q/2\)
copies of its conjugate. Wick's Gaussian generating identity pairs the
\(qd\) tensor indices, with no pair internal to a single Wick polynomial.
For any fixed pairing, the absolute tensor contraction is at most
\(\|A\|_{\rm HS}^q\). To see this, successively merge two adjacent
tensors, contracting all shared indices at once. The Hilbert--Schmidt
norm of the merged tensor is at most the product of their norms by
Cauchy--Schwarz. No internal loop is left, since all edges between the
merged vertices were contracted. Continue in each connected component.

The number of allowed pairings is at most the total number of pairings,
which is at most \((qd)^{qd/2}\). Take the \(q\)-th root and use
\(d^d\le e^d d!\), obtained by integrating \(\log t\) from one to
\(d\). This proves (10). Degree zero is immediate. The proof is valid
for complex coefficients as well.

Gaussian integration by parts in the independent variable \(\xi\)
gives the entire derivative tensor of (7). Duality against \(A\),
followed by (10) and Hölder's inequality with the \(p,q\) of (3), gives

\[
 \boxed{\qquad
 \|\partial^d\widetilde F_i(\psi_i)\|_{\rm HS}
 \le\left(\frac{qe}{c_0}\right)^{d/2}\sqrt{d!}
       \left(\mathbb E_{\xi_i}
                       |F_i(\psi_i+\xi_i)|^p\right)^{1/p}.
       \qquad}                                             \tag{11}
\]

One can first prove the identity for bounded smooth functions and then
use Gaussian dominated convergence. The growth condition in the next
section supplies that domination. Thus discontinuous characteristic
functions are allowed; they are never differentiated directly.

## 4. Uniform product domination for the actual growing cut insertions

Suppose a scalar coefficient of an activity has the explicit envelope

\[
 |F_i(\phi_i)|\le b_i
                   \exp\!\left(\frac12\phi_i^T V_i\phi_i\right).
 \tag{12}
\]

Since \(pc_0\|V_i\|\le p/4<1/2\), the exact Gaussian square completion
in (11) gives

\[
 \left(\mathbb E_{\xi_i}|F_i(\psi_i+\xi_i)|^p\right)^{1/p}
 \le b_i\det(1-pc_0V_i)^{-1/(2p)}
          \exp\!\left(\frac12\psi_i^T\widetilde V_i\psi_i\right),
 \qquad
 \widetilde V_i=V_i(1-pc_0V_i)^{-1}.
 \tag{13}
\]

Every forest covariance has the stronger comparison

\[
 \boxed{\qquad
       \Sigma_T^{-1}-p\widetilde V\ge\delta\mathbf1,
       \qquad\widetilde V=\bigoplus_i\widetilde V_i .
       \qquad}                                             \tag{14}
\]

To verify the constant, consider the full joint quadratic form

\[
 |\xi|^2/c_0+\psi^T\Sigma_T^{-1}\psi
                      -p(\xi+\psi)^TV(\xi+\psi).
 \tag{15}
\]

Put \(\phi=\xi+\psi\) only within this calculation and complete its
square at fixed \(\phi\). The result is

\[
 (\xi-c_0C_T^{-1}\phi)^T
          (c_0^{-1}\mathbf1+\Sigma_T^{-1})
          (\xi-c_0C_T^{-1}\phi)
       +\phi^T(C_T^{-1}-pV)\phi .
 \tag{16}
\]

The first matrix is at least \(c_0^{-1}\mathbf1\), the second is
at least \(\delta_0\mathbf1\), and
\(\|c_0C_T^{-1}\|\le1/4\).
Writing \(u=\xi-c_0C_T^{-1}\phi\), the direct inequality
\(|\xi|^2+|\psi|^2\le4(|u|^2+|\phi|^2)\) shows that (15) is
at least \(\delta_0(|\xi|^2+|\psi|^2)/4\).
Minimize (15) over \(\xi\) at fixed \(\psi\). Its Schur complement
is exactly the matrix in (14), proving (14) with
\(\delta=\delta_0/4\).

Let \(\nu_i\) be the centered Gaussian on the real coordinates of activity
\(i\) with precision

\[
             p\widetilde V_i+\delta\mathbf1 .
 \tag{17}
\]

This Gaussian depends only on that activity's fixed matrix \(V_i\);
it is independent of the forest, of the other compatible activities,
and of the integration parameters. If \(D_i\) is the number of its real
gauge coordinates, (9), (14) and the explicit Gaussian density formula
give the pointwise domination

\[
       d\gamma_{\Sigma_T}(\psi)
       \le\prod_i(c_0\delta)^{-D_i/2}\,d\nu_i(\psi_i).
 \tag{18}
\]

The determinant estimate in (18) uses only
\(\det\Sigma_T\ge c_0^{\sum_iD_i}\) and
\(\det(p\widetilde V+\delta\mathbf1)\ge\delta^{\sum_iD_i}\).
The exponent is nonpositive by (14). The cost depends only on the
integrated coordinates of the active family, never on the surrounding
volume.

Integrating (13) against (17) yields

\[
 \det(1-pc_0V_i)^{-1/(2p)}
       \int e^{\psi_i^T\widetilde V_i\psi_i/2}d\nu_i
 \le2^{\operatorname{rank}(V_i)/(2p)}
                  q^{\operatorname{rank}(V_i)/2}.
 \tag{19}
\]

The first determinant uses \(1-pc_0V_i\ge\mathbf1/2\).
For the second, each nonzero eigenvalue gives a ratio
\((p v+\delta)/((p-1)v+\delta)\le p/(p-1)=q\).
Zero eigenvalues cost one.

## 5. Fixed positive tensors for the complete coefficient algebra

The physical density is even in the full retained and original
Grassmann/source family. Work in that complete even coefficient algebra,
with its declared positive weights. It is commutative and its absolute
coefficient norm is submultiplicative.

For each coefficient separately require the actual envelope
\[
 |F_{i,\zeta}(\phi_i)|\le b_{i,\zeta}
                              e^{\phi_i^T V_i\phi_i/2},
 \qquad
       \sum_\zeta(\text{declared weight})\,b_{i,\zeta}\le b_i .
 \tag{20}
\]
All coefficients are included in this sum. A bound on the pointwise
norm alone is not substituted for (20).

For each ordered derivative multi-index, form a nonnegative tensor by
integrating the absolute scalar derivative of each convolved coefficient
against the fixed measure (17), summing its declared coefficient weight,
and multiplying by
\((c_0/(qe))^{d/2}(c_0\delta)^{-D_i/2}\).
Denote this tensor by \(A_i^{(d)}\). Equations (11), (13), (19) and
Minkowski's inequality, applied coefficient by coefficient, give

\[
 \boxed{\qquad
 \|A_i^{(d)}\|_{\rm HS}\le\sqrt{d!}\,w_i,\qquad
 w_i=b_i(c_0\delta)^{-D_i/2}
        2^{\operatorname{rank}(V_i)/(2p)}
        q^{\operatorname{rank}(V_i)/2}.
 \qquad}                                                   \tag{21}
\]

This is one fixed positive tensor for each activity and degree, valid in
every forest term. It is the feature needed for support-size summation.
Taking the supremum of each tensor entry separately would lose it.

The explicit constants are
\[
       (c_0\delta)^{-1}=929154393600,\qquad
                  \frac{qe}{c_0}=34080000e .
 \tag{22}
\]
The matrices and the coefficient envelopes may be large. Their complete
size dependence is displayed in \(w_i\), to be paid by the actual small
activity or rare-region factor.

For a bounded coefficient with \(V_i=0\), a sharper version replaces
\(b_i\) in (21) by its scalar \(L^p\) norm in the independent Gaussian
of variance \(\delta^{-1}+c_0\), and sums those scalar \(L^p\) norms
with the coefficient weights. This follows from (11), Jensen's inequality
and the convolution of the two independent Gaussian measures.

In particular, the hard bad-link indicator has three real coordinates.
With \(R=g^{-1/8}\), its weight obeys
\[
 w_{\rm bad\ link}
 \le(c_0\delta)^{-3/2}2^{3/(2p)}
       \exp\!\left[-\frac{R^2}
                            {4p(\delta^{-1}+c_0)}\right].
 \tag{23}
\]
Indeed the exponential moment of \(|\phi_e|^2\) at
\([4(\delta^{-1}+c_0)]^{-1}\) is \(2^{3/2}\). Its support contains
the complete three-vector; no directional restriction is used.

## 6. Exact connected forest activity and remaining matching obligations

For a compatible family of \(n\) activities, Gaussian covariance
differentiation along one forest edge \(i,j\) inserts
\[
       \sum_{a\ {\rm in}\ i,\ b\ {\rm in}\ j}
                C_{ab}\,\partial_{\psi_{i,a}}\partial_{\psi_{j,b}} .
 \tag{24}
\]
There is no factor \(1/2\): both symmetric off-diagonal covariance
blocks are differentiated. The independent covariance \(c_0\mathbf1\)
has no entry between disjoint coordinate supports.

Using (18), absolute coefficient sums and the fixed tensors in (21),
every connected tree contribution is bounded by the contraction of
\(\prod_i A_i^{(\deg_i)}\) along the positive edge entries
\[
                        (34080000e)|C_{ab}|.
 \tag{25}
\]
Products of distinct forest components factor, including their already
integrated forest Haar variables. Regrouping the exact forest identity
therefore gives a gas of Gaussian connected components, whose
compatibility is inherited from every pair of their original activities.
Their integrated-variable supports are consequently disjoint. Connecting
paths newly used in a locality norm do not add exclusions.

The companion convergence proof uses the fixed tensors, rather than an
entrywise derivative bound followed by an uncontrolled factorial sum.
Its input weights must be the actual \(w_i\) in (21), including every
source coefficient and every rough-region normalization factor.

This theorem checks the Gaussian and derivative part of that interface
for the actual positive-cut quadratic family. It does not manufacture
an activity representation, replace a physical retained Pfaffian, or
infer locality of a background-dependent coefficient from endpoint decay.
Those matching statements must use the complete scalar/source
decomposition and connected background atoms supplied elsewhere in the
current packet.
