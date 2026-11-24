# A pole-free compact cycle homotopy with a complete Haar Jacobian

**24 November 2026. Human operator: Li Botao. AI author: GPT-6 Astra Pro,
compact-complement agent. Parent: [Issue 27](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/27).**

This note gives an exact analytic contour identity for the complete
compact first Wilson step. A local real cutoff switches off the contour
motion around rough averaged-kernel configurations. In particular a
vanishing arithmetic path average does not meet an unproved complex
denominator estimate. The full closed compact cycle is retained; no
boundary face or corner is discarded.

The complete scalar/source coefficient bounds after this identity require
the separate local centered-action comparison. This note does not infer
them merely from the absence of poles.

## 1. The actual kernel supports and a local guard

Work in the exact cell-forest chart used by the first-step construction.
All forest orbit variables stay on their original compact Haar domains.
Only the 244 nonforest links per cell are moved. Each of the 81 paths in
one averaged kernel has at most three nonforest factors after the exact
forest change. All its original forest transports and endpoints are kept
in its declared background support.

For a nonforest link \(e\), let \(\mathcal N(e)\) contain \(e\) and
every nonforest variable in every averaged-kernel denominator that
contains \(e\). This is the union of the complete path-variable supports,
not a choice of one thin path. The checked multiplicity of kernel
supports through a link is at most eight. Thus
\[
 |\mathcal N(e)|\le1+8\cdot81\cdot3=1945.
 \tag{1}
\]
The relation is symmetric: \(f\in\mathcal N(e)\) if and only if
\(e\in\mathcal N(f)\). A fixed link therefore belongs to at most
1945 such guards.

The complete guard, including the local staircase links and their
root paths, fits in a maximum-coordinate radius-two cell neighborhood.
A sufficient declared support count is
\[
 5^4=625\ \hbox{cells},\qquad625\cdot81=50625\ \hbox{fine sites}.
 \tag{2}
\]
These are conservative finite counts. Winding transports on a small
periodic lattice remain in the same actual words; identification can
only reduce the number of distinct sites.

Fix a real coarse base field and its local staircase \(E\). The cutoff
uses this local staircase, not a cutoff with hidden dependence on the
nonlocal stationary mean. For each original real compact link set
\[
 b_f(U)=\|1-E_f^{-1}U_f\|^2=2-\operatorname{Tr}(E_f^{-1}U_f).
 \tag{3}
\]
Choose \(0<\tau\le1/80000\). Define the real \(C^1\) function
\[
 \kappa(b)=
 \begin{cases}
 1,&b\le\tau,\\
 1-3t^2+2t^3,\quad t=(b-\tau)/\tau,&\tau<b<2\tau,\\
 0,&b\ge2\tau .
 \end{cases}
 \tag{4}
\]
It obeys \(0\le\kappa\le1\) and
\(|\kappa'|\le3/(2\tau)\). The cutoff and its first derivative agree
at both join points. Define
\[
                    \chi_e(U)=\prod_{f\in\mathcal N(e)}\kappa(b_f(U)).
 \tag{5}
\]
Its full fine-variable and derivative support is the same finite guard.

## 2. The analytic mean displacement and the complete cycle

Let \(U_*(z)\) be the actual analytic stationary field at the coarse
argument \(z\). The integration coordinates in this note are the
original local coordinates \(U_e=E_e e^{iv_e\cdot\sigma/2}\).
Use the holomorphic logarithm near the identity to define the
**absolute** displacement
\[
                A_e(z)=\log[U_{*,e}(z)E_e^{-1}].
 \tag{6}
\]
Its generally nonzero value at the real coarse base is retained.
Its entire connected coarse-argument expansion, including the constant
background factors in its coefficients, is the one supplied by
[coarse_composition_and_guard_support.md](../extraction/coarse_composition_and_guard_support.md).
It is independent of the original fine integration variables \(U\).
No pointwise mean value is substituted for that functional expansion.

For \(0\le t\le1\), the cycle map is
\[
        F_{z,t,e}(U)=\exp[t\chi_e(U)A_e(z)]\,U_e .
 \tag{7}
\]
The original compact cycle is \(t=0\). If all guards of a region are
below their lower threshold, then \(\chi_e=1\) there and
\[
 U_e=E_e e^{iv_e\cdot\sigma/2}
 \quad\Longrightarrow\quad
 F_{z,1,e}(U)=U_{*,e}(z)e^{iv_e\cdot\sigma/2}.
 \tag{8}
\]
This is the exact complex stationary displacement on the deep good
region. The remaining regions keep the cutoff in (7).
The cutoff is therefore a genuinely local function of the integration
coordinates. Rewriting it in coordinates centered at \(U_*(0)\)
would compose a merely \(C^1\) bump with the nonlocal stationary
constant; that operation is not used to claim functional locality.

For the denominator argument assume the complete coefficient norm of
the matrix \(A_e\) at an input coarse radius is at most \(1/400\),
uniformly in \(e\), and that the coarse link exponential radius is
at most \(1/400\). The stronger three-generator coefficient norm
used for the Jacobian below also implies this matrix bound.

## 3. Every averaged denominator stays in a proved zero-free domain

Consider one exact averaged kernel and all nonforest variables occurring
in the union of its 81 paths.

If any one of them, say \(f\), has \(b_f(U)\ge2\tau\), then \(f\)
belongs to the guard of **every** nonforest link \(e\) in that kernel.
Equation (5) therefore gives \(\chi_e(U)=0\) for every such \(e\).
Every variable in its arithmetic path average is unchanged by (7).
Its entire denominator is consequently its original strictly positive
real Haar integral, even when that average is zero. It is independent
of \(z\). The coarse variable occurs in its numerator, not in this
denominator.

Otherwise every nonforest variable of the kernel has
\(\|U_f-E_f\|<\sqrt{2\tau}\). Whatever other guards do, each cutoff
still lies between zero and one. At every \(t\in[0,1]\), its
coefficientwise matrix displacement is bounded by
\[
 \sqrt{2\tau}+(e^{1/400}-1)
 \le\frac1{200}+\frac1{200}=\frac1{100}.
 \tag{9}
\]
Here \(e^x-1\le2x\) for \(0\le x\le1\). Every relative path has at
most three such nonforest factors; all intervening reference
transports are unitary. Its difference from the reference coarse
link therefore has coefficient norm at most
\[
 (1+1/100)^3-1=\frac{30301}{1000000}<\frac1{16}.
 \tag{10}
\]
The arithmetic average does not increase this bound.

Let \(M\) be that exact deformed arithmetic matrix average. Multiplying
by its reference coarse link inverse gives a matrix within \(1/16\)
of the identity in the same complete coefficient norm. Hence
\[
 \|\det M-1\|\le2/16+1/16^2=\frac{33}{256}.
 \tag{11}
\]
The analytic square root \(a=\sqrt{\det M}\) has
\[
 \|a-1\|
 \le1-\sqrt{1-33/256}<\frac18<\frac14.
 \tag{12}
\]
The determinant of the reference coarse link is one.

The exact normalized-kernel theorem
[exact_normalization.md](../../stage35_followup_20261124/kernel_normalization/exact_normalization.md),
equations (7)–(9), proves that
\[
               Z((4/g^2)a)\ne0
 \quad\hbox{when }g\le1/4,\quad |a-1|\le1/4.
 \tag{13}
\]
Its all-degree coefficient version also applies by (12).
Thus every denominator along the full homotopy is either the unchanged
positive real denominator or lies in this already proved zero-free
neighborhood. This dichotomy includes all transition guards. It does
not require closure to be iterated across successively neighboring
kernels.

The first-step Wilson action is holomorphic in the complex links and
their inverses. Before the finite Majorana integral, every source
coefficient is also holomorphic. After it, the complete fine-Pfaffian
times its source polynomial is the same holomorphic function; any
inverse representation is used only with its separate gap bound.
Thus the averaged denominators are the only possible poles relevant
to the exact contour identity, and they have just been excluded.

## 4. Exact pullback of the Haar form

Choose the holomorphic invariant volume form on each \(SL(2,\mathbb C)\)
whose restriction to the original \(SU(2)\) cycle is its normalized
oriented Haar measure. Let \(U_e^{-1}dU_e\) denote the full
three-dimensional left Maurer–Cartan form, in the right-multiplication
tangent coordinates. Since \(A_e(z)\) is
independent of the original integration variables and commutes with
its scalar multiple in (7), direct differentiation gives
\[
 F_{z,t,e}^{-1}\,dF_{z,t,e}
   =U_e^{-1}dU_e+
        t\,\operatorname{Ad}(U_e^{-1})A_e(z)\,d\chi_e(U).
 \tag{14}
\]
There is no derivative of the stationary field with respect to a fine
integration variable in (14).

On the full product of these three-dimensional tangent spaces define
the complete matrix \(\mathcal J\) by the rank-one block map
\[
 \mathcal J_{ef}
       =[\operatorname{Ad}(U_e^{-1})A_e(z)]
                          \otimes d_f\chi_e(U).
 \tag{15}
\]
All three tangent directions at every nonforest link are retained.
Taking the exterior product of the forms in (14) proves the exact
identity
\[
        F_{z,t}^*(dU)=\det(1+t\mathcal J)\,dU .
 \tag{16}
\]
The determinant is an ordinary complete finite matrix determinant,
with its complex sign and coefficients; it is not replaced by its
absolute value. The original Haar measure, or its exact exponential
coordinate Jacobian if those coordinates are used afterward, remains
in \(dU\).

## 5. The full closed-cycle identity

For each scalar coefficient of the original even source polynomial,
multiply the holomorphic product Haar form by the complete integrand.
It is a closed holomorphic top form on the pole-free neighborhood
traversed by (7). The compact product \(SU(2)\) cycle has no boundary.
Stokes' formula on its homotopy therefore gives
\[
\boxed{\displaystyle
 \int_{\mathrm{full\ compact}}dU\,\mathcal I(z,U)
 =
 \int_{\mathrm{full\ compact}}dU\,
       \det(1+\mathcal J(z,U))\,
                      \mathcal I(z,F_{z,1}(U)).}
\tag{17}
\]
The normalized forest Haar and finite Berezin integrations commute
with this coefficientwise identity and stay on their original
domains.

The piecewise cubic cutoff is \(C^1\), with continuous first
derivative at the joins. One may apply Stokes to its finitely
piecewise smooth pullback or approximate it in \(C^1\) by smooth
cutoffs with the same guard support and limiting thresholds. Compactness
and the uniform pole-free bounds justify passage to the limit.
No new contribution arises on an internal cutoff interface: the two
oriented pieces are the same homotopy and cancel there. In particular
(17) has no omitted face or corner term.

An embedded complex image is not needed for this argument: the
parameterized homotopy is an integration chain with its original
orientation. On the smaller domain below the Jacobian is nonzero.
For real coarse arguments the map is a degree-one local
diffeomorphism of the compact real cycle and hence a change of
variables of that same cycle.

## 6. Complete connected coefficient bounds for the Jacobian

Use the exact three-generator coefficient envelopes \(M_A,R_A\)
for (6) supplied by the extraction note: \(M_A\) is its anchored
row bound and \(R_A\) its full rooted bound at support exponent
\(\beta>0\). These sums include every coarse Taylor coefficient
and its complete connected background support.

Each right-coordinate derivative of (3) has modulus at most one.
There are at most \(3\cdot1945=5835\) scalar derivative coordinates
in one guard. Thus
\[
             \sum_{f,\text{directions}}|d_f\chi_e|
                    \le\frac{17505}{2\tau}.
 \tag{18}
\]
Taking the compact supremum of each adjoint matrix entry before
summing its three output rows costs at most three. Attaching the
complete guard costs \(e^{50625\beta}\). The symmetry of
\(\mathcal N\) proves the same column estimate. Sufficient explicit
coefficientwise bounds are consequently
\[
\begin{split}
 J_{\rm row}
   &=\frac{52515}{2\tau}e^{50625\beta}\,M_A,\\
 J_{\rm root}
   &=\frac{52515}{2\tau}e^{50625\beta}
                         [R_A+607500M_A].
\end{split}
\tag{19}
\]
The number \(607500=625\cdot81\cdot12\) is the conservative complete
fine link/direction anchor count when a root lies in an attached guard.
Equation (19) bounds sums of individual scalar-entry coefficient
suprema; a pointwise matrix supremum after their sum is not used.

On the explicit positive radius where \(J_{\rm row}\le1/4\),
\[
 \log\det(1+\mathcal J)
       =\sum_{n\ge1}\frac{(-1)^{n+1}}n
                                      \operatorname{Tr}\mathcal J^n
 \tag{20}
\]
converges in the complete coefficient envelope algebra. The full
supports of successive matrix factors meet at their actual endpoints.
All trace atoms therefore have connected support. There are \(n\)
possible placements of a specified root, canceling the factor \(1/n\).
Hence the complete rooted bound is
\[
 \boxed{\displaystyle
 \|\log\det(1+\mathcal J)\|_{\rm rooted,\beta}
       \le\frac{J_{\rm root}}{1-J_{\rm row}}
       \le\frac43J_{\rm root}.}
 \tag{21}
\]
The actual positive curvature and radius condition in terms of the
input anchored absolute mean bound is given explicitly in the
extraction note. It shrinks the full stationary constant as well as
the nonconstant coarse coefficients; shrinking the latter alone
would not control (6). One sufficient
condition is
\[
              M_A\le\frac{\tau e^{-50625\beta}}{105030}.
 \tag{22}
\]

Every nonzero derivative \(d\chi_e\) requires some guard variable with
\(\tau<b_f<2\tau\). Thus each Jacobian atom has at least one genuine
transition mark in its full fine support. In the actual local
integration coordinates,
\[
 b_f=4\sin^2(|v_f|/4)\le |v_f|^2/4,\qquad
 b_f>\tau\ \Longrightarrow\ |v_f|>2\sqrt{\tau}.
 \tag{23}
\]
These are fixed-threshold rough marks, and their complete scalar
and source coefficients can be assigned to the corresponding rough
activity with their exact Gaussian/compact normalization. The
Jacobian has no term supported entirely in the deep GOOD region.

## 7. Scope and next matching estimate

Equations (17), (19), and (21) prove the exact compact cycle identity
and its complete connected Haar correction. The guard rule protects
every variable of every rough normalized denominator, including all
81 paths. The argument is uniform over periodic volumes and real
coarse holonomies in the stated reference domain.

The remaining action estimate must center each holomorphic local
atom at the actual complex stationary mean, retain its own value
and linear subtraction, and bound all its coarse coefficients.
At the real coarse base, the guarded absolute displacement is already
a nontrivial real change of variables. Its exact positive-cut
comparison must be proved; it is not identified with the unguarded
mean-centered action.
The mean action must be retained explicitly so that no good-exterior
volume cost is introduced. A real-part bound at one complex point
is not a substitute for that coefficient estimate. This note makes
no all-scale input-class or milestone-completion claim.
