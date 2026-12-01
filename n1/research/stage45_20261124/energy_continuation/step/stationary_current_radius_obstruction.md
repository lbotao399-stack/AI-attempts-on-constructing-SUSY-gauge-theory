# An actual stationary current coefficient at moving curvature radius

24 November 2026, Pacific date. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, agent curved_step.
Issue 72; Wilson–Majorana; input
8316bf4e302d1e3c734f433907e174c983628666,
tree 14cf174860b37f6849d2dcc1cd18ddabf35d5ee9.

**Claim.** On the actual first Wilson stationary field, the constant
fine-fluctuation coefficient of the physical current source \(S_\mu/g\)
has the exact positive lower bound in (19), on a coarse curvature
domain of radius \(g^{3/4}\).
Thus it cannot be included in the elementary-source primitive ball
at a fixed positive current-source radius. The entire source
translation in the companion note retains it.

This is an obstruction to that unintegrated source norm. It is not
a divergence theorem for a normalized physical expectation, a
failure of supersymmetry restoration, or a restriction of the
fine integration space. Background energy estimates may control
it after integration.

## 1. An unrestricted first-step stationary test

Use the original Cartan generator \(T_3=-i\sigma_3/2\), and a
retained test configuration with
\[
 \bar U_{x,2}(t)=\exp(t\,(-1)^{x_1}T_3),\qquad
 \bar U_{x,\mu}(t)=\mathbf1\quad(\mu\ne2).
 \tag{1}
\]
Choose retained periods \((9,18,9,9)\). All periods permit the
next factor-three block and are at least nine. The fine integral
still ranges over every original gauge link and Majorana coordinate,
with its original temporal spin sign. Only the external argument
of that full integral is evaluated at (1).

The \(g=0\) dimensionless scalar transition is the exact
\(4(a-f)\) limit of the normalized kernel. The full-coordinate
stationarity proof for its axial linear mean is
[PR 71 full_space_review.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ff9f764c10e2c1f52717f777ba68581081936e0e/n1/research/c15_axis_quartic_20261125/full_space_review.md).
That proof pairs the original 81-path block with arbitrary
four-dimensional link variations; it does not vary only the
axial profile.

For one period of six fine longitudinal sites the transverse
linear profile is exactly
\[
 (y_0(0),\ldots,y_0(5))
 =\frac1{119}(3,5,3,-3,-5,-3).
 \tag{2}
\]
An independent exact solve, using the ordinary periodic
Laplacian \( (Ly)_x=2y_x-y_{x-1}-y_{x+1}\), is
\[
 \left(27L+B^TB\right)y_0
 =(1,1,1,-1,-1,-1)^T,\qquad
 (By_0)_X=\sum_{r=0}^2 y_0(3X+r).
 \tag{3}
\]
Here \(B\) is the displayed complete three-point sum, not a
restriction of the original 81-path map. The full-coordinate
adjoint calculation in the cited proof supplies its exact
appearance on this test.

The plaquette fluxes and linear clover coefficients are respectively
\[
\begin{split}
 &(y_0(x+1)-y_0(x))_{x=0}^5
       =\frac1{119}(2,-2,-6,-2,2,6),\\
 &\left(\frac{y_0(x+1)-y_0(x-1)}2\right)_{x=0}^5
       =\frac1{119}(4,0,-4,-4,0,4).
\end{split}                                                    \tag{4}
\]
The required longitudinal pure-gauge correction is
\((-22,22)/1071\) on the two blocks. It cancels the complete
longitudinal block residual and changes no plaquette.
All original components perpendicular to this Cartan background
are retained; their linear stationary force vanishes by the full
Cartan stabilizer.

At a site with \(x_1=0\), equation (4) gives the exact scalar
coefficient
\[
 [t]F_{12}^3(x;U_{*,0}(t))=\frac4{119}.
 \tag{5}
\]
The subscript \(0\) here indicates the dimensionless classical
kernel, not a truncation of the physical field.

## 2. The exact finite-width kernel and an explicit error bound

The actual finite-\(g\) stationary mean must be used. For a single
kernel let the first-order residual path angles have first and
second averages \(m_1,m_2\). Direct expansion of the complete
normalized kernel gives its quadratic coefficient
\[
 \frac12\left[
    m_1^2+
 \left(1-\frac{Z'(4/g^2)}{Z(4/g^2)}\right)(m_2-m_1^2)
 \right],
 \quad
 Z(t)=\sum_{n\ge0}\frac{(t^2/4)^n}{n!(n+1)!}.
 \tag{6}
\]
This follows without dropping a normalizer:
\[
 V_g=4(1-f)+g^2\{\log Z(4a/g^2)-\log Z(4/g^2)\},
 \quad
 f=1-\frac{m_2t^2}{8}+\text{terms of degree at least four},
 \quad
 a=1-\frac{(m_2-m_1^2)t^2}{8}
                        +\text{terms of degree at least four}.
 \tag{7}
\]
In (7) \(t\) is the external amplitude of (1). The argument
\(4/g^2\) of \(Z\) is kept distinct from this amplitude.

The coefficient in parentheses in (6) satisfies the exact bounds
\[
 0<1-\frac{Z'(4/g^2)}{Z(4/g^2)}\le\frac{3g^2}{8}.
 \tag{8}
\]
To prove the upper bound, write the Haar integral defining \(Z(s)\)
using \(u=1-\operatorname{Tr}U/2\):
its positive density is a constant times
\(e^{-su}u^{1/2}(2-u)^{1/2}\) on \(0<u<2\).
The expression \(1-Z'(s)/Z(s)\) is its mean of \(u\).
Relative to the gamma density \(e^{-su}u^{1/2}\) on \(u>0\),
the multiplier \((2-u)^{1/2}\mathbf1_{u<2}\) is nonincreasing.
For independent gamma variables \(u,v\),
\((u-v)(w(u)-w(v))\le0\); integration proves that weighting by
\(w\) cannot increase the mean. The gamma mean is \(3/(2s)\),
which gives (8) at \(s=4/g^2\).

Work now in the original forest-relative scalar coordinates.
At the staircase every path equals its specified coarse link.
Thus the variance in (6) has no linear forcing from the coarse
amplitude. The Wilson forcing is independent of \(g\).
Let \(H_g,H_0\) be the full flat fine Hessians of these two
normalized dimensionless actions. Then
\[
 H_g-H_0\ge0,\qquad H_0\ge\frac1{6816}\mathbf1 .
 \tag{9}
\]
The second bound is a weaker version of the actual first-step
positive cut bound. It applies to all independent forest-relative
coordinates.

For an entirely explicit finite-volume norm bound, each of the
four kernels per cell contains paths of length below forty.
The squared Euclidean norm of a path's linear coordinate vector
is at most \(40^2\). Bounding its covariance by its second moment
and including all three colors gives
\[
 \|H_g-H_0\|\le7200 V_c g^2,\qquad
 V_c=9\cdot18\cdot9\cdot9=13122 .
 \tag{10}
\]
The estimate uses (8). It is deliberately much larger than the
actual three-nonforest-link count.

The physical link angles in the explicit classical linear lift
have magnitude below one. A root-fixed tree path has at most
eight links. Consequently its forest-transformed relative
linear coordinates have absolute value at most
\(1+8+8+1=18\), the final term being the staircase subtraction.
The number of real nonforest coordinates is
\(732V_c=9605304\). The resolvent identity applied to the same
forcing in (9) therefore gives
\[
 \|u'_{*,g}(0)-u'_{*,0}(0)\|_2
 \le6816\cdot7200V_c\cdot18\sqrt{732V_c}\,g^2.
 \tag{11}
\]
The linear clover functional has row sum at most four. Replacing
the square root in (11) by the larger integer \(732V_c\) yields
the exact sufficient bound
\[
 \left|
 [t]F_{12}^3(x;U_{*,g}(t))-\frac4{119}
 \right|
 \le445354374485046067200\,g^2.
 \tag{12}
\]
In particular, for
\[
 0<g\le
 \left(119\cdot445354374485046067200\right)^{-1/2},
 \qquad
 [t]F_{12}^3(x;U_{*,g}(t))\ge\frac3{119}.
 \tag{13}
\]
This is a statement about the exact finite-\(g\) normalized
stationary field. No equality with its classical limit is assumed.

## 3. A genuine curved stationary background, not only its derivative

The stationary theorem supplies a common positive analytic amplitude
radius for this fixed compatible torus, uniformly for \(g\le1/4\).
Choose a radius \(\rho_T>0\) inside that theorem's explicit
coarse radius and retain its complete coefficient bound for
\(F_{12}^3(x;U_{*,g}(t))\). A sufficient bound is
\[
 \sum_{n\ge0}|[t^n]F_{12}^3(x;U_{*,g}(t))|\rho_T^n
       \le B_F,\qquad B_F=\frac{2B_S}{h_{\rm fine}},
 \tag{14}
\]
using (14) of the companion source note and its larger domain.
One may take \(\rho_T\) to be half that domain's common component
radius. The link amplitudes in (1) have magnitude at most one,
so this substitution fits every original coarse slot.

The unique stationary solution is Cartan by its stabilizer.
Conjugation reversing \(T_3\) sends \(t\) to \(-t\), so the
current curvature coefficient in (14) is an odd analytic function.
Its entire nonlinear remainder obeys
\[
 \left|F_{12}^3(x;U_{*,g}(t))
                 -t[t]F_{12}^3(x;U_{*,g}(t))\right|
       \le B_F |t|^3/\rho_T^3
       \quad (|t|\le\rho_T).
 \tag{15}
\]
Every higher coefficient is included in this inequality.

Choose
\[
 0<t_c\le
 \min\left\{\frac{\rho_T}{2},
                  \sqrt{\frac{\rho_T^3}{119B_F}}\right\},
 \qquad t=t_c g^{3/4}.
 \tag{16}
\]
Equations (13), (15), (16), for \(g\le1\), give the quantitative
actual-background lower bound
\[
\boxed{\qquad
 \frac{F_{12}^3(x;U_{*,g}(t_cg^{3/4}))}{g}
          \ge\frac{2t_c}{119}g^{-1/4}.
 \qquad}                                                       \tag{17}
\]
The nonzero coarse plaquettes in (1) are \(e^{\pm2tT_3}\).
Their exact chord bound is
\(\|\mathbf1-\bar U_p\|=2|\sin(t/2)|\le |t|\);
all other plaquettes are identity.
Thus the intrinsic curvature bound is \(t_cg^{3/4}\).
This test introduces no condition on the internal integration
variables or any topological sector.

Keep all six actual curvature planes. The coefficient matrix of
the full spinor \(\lambda^3(x)\) in the stationary current is
\[
 [\lambda^3(x)]S_\mu(x;U_{*,g}(t),\lambda)
       =\sum_{\rho<\sigma}F_{\rho\sigma}^3(x;U_{*,g}(t))
                                    \gamma^{\rho\sigma}\gamma_\mu .
 \tag{18}
\]
The bracket denotes the full four-by-four coefficient matrix; the
other color coefficients also remain. Clifford trace orthogonality
gives the exact Hilbert–Schmidt identity
\[
 \left\|\sum_{\rho<\sigma}F_{\rho\sigma}^3
                    \gamma^{\rho\sigma}\gamma_\mu\right\|_{\rm HS}^2
             =4\sum_{\rho<\sigma}|F_{\rho\sigma}^3|^2 .
 \tag{18a}
\]
For a four-by-four matrix its operator norm is at least one half
its Hilbert–Schmidt norm. Its complete spinor coefficient norm is
therefore at least \(|F_{12}^3|\), with every other plane retained.
This avoids assuming a nonlinear single-plane reduction of the
finite-width mean. At any fixed positive
current-source radius \(r_\zeta\) and fine Majorana radius
\(h_{\rm fine}\), the unintegrated source exponent has lower bound
\[
\boxed{\quad
 \left\|\frac{\zeta^TS_*\lambda}{g}\right\|
 \ge r_\zeta h_{\rm fine}\frac{2t_c}{119}g^{-1/4}.
 \quad}                                                       \tag{19}
\]
This is already one actual coefficient of the complete physical
source map. Higher coefficients cannot reduce an absolute
coefficient norm. The exact source translation and its contacts
are therefore necessary in a moving-chart source calculation.

The finite-volume constants in (10)–(17) provide a single compatible
counterexample, which suffices against a bound claimed uniformly
over all compatible volumes. The centered-source upper bound of the
companion note, by contrast, is uniform in volume.

## 4. Scope of the concurrent scalar sixth-order result

The current source calculation does not assume that the canonical
scalar reference matches the physical stationary value. At the
explicit PR 71 head above,
[sixth_reference_review.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ff9f764c10e2c1f52717f777ba68581081936e0e/n1/research/c15_axis_quartic_20261125/sixth_reference_review.md)
proves the normalized two-profile difference
\[
 [t^6]\bigl(A-R\bigr)
 =-\frac{7104764066755}{841100226985984}\ell
 -\frac{2745244749468437684880229}
        {10032110808596950000418684928}<0
 \quad(\ell\ge0).
 \tag{20}
\]
Here \(A,R,\ell\) are that note's exact classical action,
quartic-repaired reference and fixed damping parameter.
All arbitrary single-plaquette class-function tails cancel in
that test, including coupling-dependent coefficients. The result
excludes that fixed-\(\ell\) repair with a common stiffness from
giving a uniformly bounded fixed-chart residual.

It does not exclude a background energy norm, a further nonlocal
sixth-order correction, a fully nonlinear reference, or a proved
coupling-dependent choice of \(\ell\).
Neither (20) nor the source obstruction (19) is a proof that the
full physical construction is impossible. Every scalar compensation
and source coefficient remains in the work of the parent task.

The exact replay checks (2)–(5), the integer in (12), and the
source-translation algebra. The analytic estimates (8)–(19) are
the proof above; finite arithmetic alone does not establish them.
