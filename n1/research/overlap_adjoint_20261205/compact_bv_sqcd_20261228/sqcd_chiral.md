# A sector test with squarks, gluinos and quarks present

This gives an exact mixed saturation experiment inside the finite SQCD integral, and a nonvanishing result for ordinary chiral probes along a family of higher-order scalar counterterms. The first leaves the action fixed and uses a special scalar insertion. The second leaves the probes fixed and varies a coefficient beyond the one-loop matching order. Neither proves a chiral condensate in a continuum limit.

## 1. The word and its charges

Use [Regulator (7)–(10)](regulator.md#3-vectorlike-sqcd-with-exact-chiral-columns) with $\mathcal W=0$, the original Yukawa term or the filter of [Matching](sqcd_matching.md), and an integrable prescription such as a positive soft mass for the original model or [the stable matched action](sqcd_stability.md). Write $S_{\rm sc}$ for the **entire** bosonic action involving $\phi$, including scalar hopping, the D-term and all the chosen additional scalar terms. The gauge weight is separate. Take the global form, topology, orientation and unit torus of [Chiral sectors](simple_chiral.md). Require the matter representation to descend. In a unitary irreducible $R$ take $f$ vectorlike pairs, $W$ the realification of $R^{\oplus f}$, $E=W_{\mathbb C}$ and $n=2f\dim_{\mathbb C}R$. Use the index-matched collar of [Center](center.md). Fix
$$
    \xi=k-P_{(\ ,\ )}(\lambda),\quad
    \nu_{\rm ad}=2h^\vee\xi,\quad \nu_W=2 f\ell_R \xi,\qquad
    r_\lambda=h^\vee|\xi|,\quad r_\psi=f\ell_R|\xi|.                \tag{1}
$$
The two $r$ numbers are nonnegative integers. For $\xi\ne0$ let $\sigma=\operatorname{sgn}\xi$. For each $\eta=\lambda,\psi$ use the coefficient of the product of its $r_\eta$ parameters in
$$
    \exp\left(\frac12\sum_{x,j} t_{\eta,j}f_{\eta,j}(a x)\,
                   L_\eta(x)^T C P_\sigma L_\eta(x)\right),
    \qquad L_\eta=\eta+X_\eta .                                     \tag{2}
$$
Take the product of the two coefficients, denoted $O$. Each test is nonnegative continuous and positive on an open set. All can be supported at mutually separated regions. For $\xi=0$ take $O=1$. When needed multiply by the gauge class indicator $1_{\xi}$ for the specified flux and integer. Its use is important at nonzero Yukawa coupling, since the separate gluino and quark axial rotations are not symmetries there.

Each bilinear in (2) is gauge invariant. On the realification it pairs a defining block and its dual and has baryon zero. For the scalar charge $u=1-h^\vee/(f\ell_R)$ the total $R$ charge of the word is
$$
             2\sigma(r_\lambda+(u-1)r_\psi)=0 .
$$
Thus the word passes the common rotation, while probing the anomalous separate counts. For defining $SU(3)$ quarks at $\xi=1$ this is three gluino bilinears and $f$ quark bilinears. The ultraviolet source is in the **summed** letters. At vanishing Yukawa, integrating the $X$ Gaussian in (2) gives exactly (2) of Chiral sectors on the original variables. To see the unit subtraction, on a paired line the term quadratic in $X$ integrates to $-1$ in the exponent convention of Regulator. The terms linear in $X$ vanish. Each paired two-form in $L$ squares to zero and there are no cross-line $X$ contractions in this basis. This proves the claim at every coincident order.

Let $p_*(U)$ denote the undivided value at zero Yukawa of the **fermionic** coefficient of (2) with both auxiliary Gaussian factors integrated. It is a product of the two nonnegative coefficients (5) of Chiral sectors. This is an evaluation at a special value of the interaction. The original measure at nonzero Yukawa still uses its full skew matrix. By [Minimal kernel](minimal_kernel.md) a single smooth connection attains the minimal nullity of every required irreducible at once. The indices in (1) have the same sign. On sampling, the product $p_*(U)$ is positive on a common open subset of the required class and zero outside the specified signed index in that flux. Hence
$$
            I_*=\int 1_\xi\, W(U)\,p_*(U)\,dU>0                      \tag{3}
$$
at every sufficiently fine lattice for each fixed topology and tests. Throughout, use the corresponding corrected weights when a background is imposed.

## 2. A scalar insertion that gives exactly (3)

The full Grassmann integrand in the presence of (2) is a polynomial of real scalar degree at most $4n$ in the variables at any **one** site after removing $e^{-S_{\rm sc}}$. Each factor of the Yukawa exponent at that site uses one of only $4n$ independent matter forms $L_\psi(x)$ and one scalar of degree one. More than $4n$ such factors vanish in the exterior algebra. The gluino filter reaches other sites but does not change this count. Coefficient extraction and Berezin integration cannot increase the degree. This bound does not depend on the number of lattice sites.

Choose a smooth nonnegative bump $\chi(s)$ on $s\ge0$, supported on $[0,1]$ and positive on $(0,1)$. Solve the finite positive-definite system for $c_0,\ldots,c_{2n}$
$$
  \sum_{j=0}^{2n}G_{ij} c_j=\delta_{i0},\qquad
    G_{ij}=\int_0^1\frac{s^{n-1}}{\Gamma(n)}
                         \chi(s)s^{i+j}\,ds,\qquad 0\le i\le2n.
$$
A nonzero polynomial has positive squared integral against this weight, proving invertibility. Set
$$
       R_n(\phi)=\chi(\|\phi\|^2)\sum_{j=0}^{2n}c_j\|\phi\|^{2j}.
$$
Spherical integration on $\mathbb C^n$ with $d^{2n}\phi/\pi^n$ annihilates odd polynomials and gives the radial moment with $s^i$ on a homogeneous polynomial of degree $2i$. Thus integration against $R_n$ evaluates **every** polynomial of degree $\le4n$ at zero. The sign changes of $R_n$ are essential.

For the original finite interacting integral $I$ put
$$
       \mathcal R(U,\phi)=e^{S_{\rm sc}(U,\phi)}\prod_x R_n(\phi_x).
$$
This is a gauge-invariant, baryon-neutral, $R$-invariant, bounded smooth scalar insertion on every fixed lattice. Its factors are supported on a compact set in all scalar arguments. It can be written as a product of onsite and bond factors. Integrating the scalars one site at a time now gives the exact identity
$$
                  \boxed{ I(1_\xi\,\mathcal R\,O)=I_*>0. }          \tag{4}
$$
No auxiliary inverse or fixed-field vacuum normalization was used. In a twisted flux the necessity of the class indicator for this special projection can be dropped when the adjoint index uniquely specifies the class being tested within the flux. The contact prescription in (2) applies unchanged.

The insertion has **extensive support** and its bound can grow rapidly with volume. It is a way to prove detection in the full source integral and to test signs. It does not show that the same chiral word without the scalar insertion is nonzero at every value of the undeformed couplings. For polynomial source spaces one still obtains a nonzero finite linear combination. For a fixed matrix coefficient of $O$ after Berezin integration, its total variation in the remaining variables has all exponential moments in the scalar norm by Gaussian or stable quartic decay. Polynomials in the real scalar entries times continuous functions of the compact links are dense in $L^2$ of that finite variation measure. Indeed an orthogonal vector would give a finite complex measure against each continuous link function whose scalar Fourier transform is entire by Cauchy–Schwarz, with all Taylor coefficients zero. Fourier uniqueness and density of the compact-coordinate tests force that vector to vanish. Thus the left side of (4) can be approximated by finite polynomial observables, and hence one finite combination has nonzero integral. Gauge and common phase averaging preserves the value and polynomial degree.

## 3. Keeping (2) itself as the probe

For a different result add to the scalar **action**
$$
                  h g^6\sum_x\|\phi_x\|^4,\qquad h\ge0 .            \tag{5}
$$
This is a higher-order change to a marginal coupling. It preserves the indicated internal symmetries. It changes the finite supersymmetry breaking by the variation of (5). In particular for $v=g\phi$ the extra local action is $h g^2\|v\|^4$ and the change of the first variation in the positive exponent is $-4 h g^6\|\phi\|^2\operatorname{Re}(\phi^\dagger Q_{\rm susy}\phi)$ with the real differential extended linearly. In writing this real part for complexified variations use half the sum of the two formally conjugate terms. The change of (5) needs no new field in the BV lift. Keep the requested Yukawa coefficient and all terms of the matched one-loop prescription.

For fixed $g>0$, lattice and profiles as in section 1, $I_h(1_\xi O)$ is holomorphic in $\operatorname{Re} h>0$. In the stable matched model it extends across zero since the existing quartic is bounded below by $c_g\sum_x\|\phi_x\|^4$ up to lower-degree terms. Put $b=hg^6$ and rescale $\phi=b^{-1/4}z$ at $h\to+\infty$. The mixed terms and the original scalar action tend to zero on every fixed $z$. The Grassmann coefficient has bounded polynomial growth in $z$ uniformly for $b\ge1$, and the quartic damping dominates any fixed quadratic growth. Thus
$$
        \lim_{h\to+\infty} b^{nV/2} I_h(1_\xi O)
             =\left(\frac{\Gamma(n/2)}{2\Gamma(n)}\right)^V I_*>0 . \tag{6}
$$
For a nonzero sector this uses the minimal common sample. For the ordinary untwisted vacuum the identity-link neighborhood suffices, see [Regulator (5)](regulator.md#2-the-one-gluino-result).

It follows that in the stable matched theory for **each fixed** $g$, sufficiently fine box and fixed sector probe, the amplitude is nonzero for all sufficiently small $h>0$. It has at most finitely many positive exceptional $h$ by analyticity across zero and (6). The untwisted denominator obeys the same assertion. For any prescribed countable family of such lattices, couplings, models and probe lists a single $h$ can be chosen in any interval $(0,h_0)$ so that all these conclusions hold simultaneously on the boxes past the respective seed thresholds. A common vanishing sequence $h_j=c\,\epsilon_j$ with any prescribed positive upper scales $\epsilon_j$ can be used by excluding at most countably many $0<c<1$. No choice of $h$ is needed for (4). The exceptions cannot be inferred just from charge selection.

At fixed box for the matched model the small-$g$ conclusions of [Stability](sqcd_stability.md) are unchanged at leading order for bounded $h\ge0$. Indeed $|1-e^{-h g^2\sum\|v_x\|^4}|\le h g^2\sum\|v_x\|^4$. The absolute moment bound of Stability gives an $O(hg^2)$ error in the original vacuum units for bounded tests and the scaled polynomial insertions with controlled minors. This bound need not be small **relative to a rare sector** or uniform in a growing box. Neither (4) nor (6) supplies the missing interacting SQCD continuum estimate.

For finite evaluations of the contact, the kernel polarization and the scalar moment projection see [check_chiral_sectors.py](check_chiral_sectors.py).
