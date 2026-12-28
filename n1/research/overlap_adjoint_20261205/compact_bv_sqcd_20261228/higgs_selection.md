# Selecting one regular vacuum orbit in the compact integral

In [the unmodified limit](higgs_charges.md#4-all-four-charges-and-the-vacuum-multiplicity) the rescaled scalar is a random constant. Here we give a local, gauge-invariant deformation of the **finite** action whose four-space limit has a unique vacuum. We also describe smaller deformations which leave the mixture but change its distribution. These choices change the finite SQCD theory. They provide weak-coupling sectors, without asserting dynamical vacuum selection by the undeformed action.

## 1. The finite prescription and its sign

Take $n>3d$ as in [Large boxes](sqcd_volume.md), $a=\ell\rho$, $\ell>0$, and let $Z_*\in\mathcal C$ be any regular moment zero. Put $\mathcal O_*=G Z_*$, a compact embedded submanifold of the real scalar space, with the full group including disconnected components. For example a real fully supported paired scalar gives such a point, and the orbit may also be genuinely complex. At the **action** level add
$$
      \boxed{\quad S_{\rm pin}=\frac{h_N}{V}\sum_x
                      W\left(\frac{g\phi_x}{\rho}\right),
                  \qquad h_N>0,\qquad h_N\to\infty .\quad}             \tag{1}
$$
Take $W$ real, smooth, invariant, nonnegative, zero exactly on $\mathcal O_*$ and bounded away from zero outside each open neighborhood of that orbit. Use polynomial growth of all its fixed derivatives. For a concrete choice take $W=\frac12\operatorname{dist}^2(\cdot,\mathcal O_*)$ on a small metric tube. This is smooth there by the unique nearest point property. Splice it by an invariant smooth cutoff inside a larger such tube to $1+\|Z\|^2$ outside. Each value being averaged on the splicing annulus is positive, so the required property holds. A useful choice is $h_N=\log N$, making the action per site on bounded rescaled fields vanish. No background is fixed on a boundary link.

At fixed $N$ use the proof of [Stability](sqcd_stability.md) with the added nonnegative term $h_N V^{-1}\sum W(v_x/\rho)$ in $P(v)$, $v=g\phi$. All local lower bounds still hold with positive constants and the upper bounds persist. The dependence on $g^{-2}$ after the scalar substitution is unchanged. The proof of the sign on the minimum set is identical. We give a more general reality argument since $W$ need not preserve $v\mapsto-\bar v$.

Reflect sites by $\vartheta x=(\mathbf x,N-1-x_4)$, invert each reversed link and keep the scalar values at the reflected sites **without** internal conjugation. The cut on the last time link maps to itself with reversed orientation. In each real color module this takes the four signed shifts to their reflected versions, with the fourth replaced by its inverse. Use $S=C\gamma_4$ from [Maxwell section 2](maxwell.md#2-reflection-and-the-positive-space), and $R=i S$. Then
$$
 R^{-1}\bar\gamma_\mu R=\epsilon_\mu\gamma_\mu,\quad
 R^{-1}\bar\Gamma R=-\Gamma,\quad R^T\bar C R=C,\quad \det R=1 .
$$
Thus site reflection and internal $R$ take the complex conjugate of the spin kernel to the reflected one by congruence. For the polar part this follows directly for $B$ of Regulator (2), hence also for $B(B^\dagger B)^{-1/2}$. The conjugated mass coefficients exchange their two chiralities exactly when the spin projections do. The real adjoint filter is reflected by the same site permutation. This includes both members of every auxiliary pair. Site permutation of blocks of size a multiple of four has determinant one. Consequently $p(U^\vartheta,v^\vartheta)=\overline{p(U,v)}$ in the prescribed orientation. The bosonic density is invariant, since the plaquette factor is central and inversion symmetric and each reflected difference has the same norm. This proves reality also for (1). It is an antilinear identity for the integral and does not imply a finite-spacing positive transfer operator.

By [Limits (5)](sqcd_limits.md#3-above-the-threshold), at each $N$ the first-limit coefficient is multiplied by the expectation
$$
                         r_N=\nu_N(e^{-h_N W(Z)}),                     \tag{2}
$$
where $\nu_N$ is the probability distribution of $Z=z_0/\rho$ in Large boxes. The first-limit conditional spin and boson laws are unchanged. Indeed the added density tends pointwise to the factor in (2) in all regular charts and is bounded by one. The singular estimates are upper estimates and therefore still apply. The new fixed-box coefficient is strictly positive. In particular the diagonal selection must now use **its own** vacuum normalization. There is no lower bound assumed on (2) uniform in $N$.

## 2. Convergence and the cost of selection

The tilted measures $\nu_N^W=r_N^{-1} e^{-h_NW}\nu_N$ converge weakly with every polynomial moment to the invariant probability on $\mathcal O_*$. For any fixed complement of a neighborhood of the orbit, let $\eta>0$ be a lower bound on $W$ there. The open set $W<\eta/2$ has positive limiting probability under (2) of Large boxes. Thus $r_N\ge c_\eta e^{-h_N\eta/2}$ eventually. The contribution outside the neighborhood relative to this is $O(e^{-h_N\eta/2})$ by the uniform polynomial moments of $\nu_N$, also after polynomial insertions. Tightness and invariance give the claim since the compact orbit has one invariant probability.

For the choice equal to half the squared distance near $\mathcal O_*$ there is a sharper result. Write $k=2(n-d)$ and let $\operatorname{vol}\mathcal O_*$ use **induced** volume. Then
$$
              r_N\sim (2\pi/h_N)^{k/2}
                 \frac{\operatorname{vol}\mathcal O_*}{\mathcal J_\infty}
                     \frac{e^{-T(Z_*)}}{\sqrt{\det M(Z_*)}}.            \tag{3}
$$
The closest orbit point is asymptotically uniform and, conditionally there in the sense of a normal bundle, $\sqrt{h_N}$ times the perpendicular displacement converges to a standard Gaussian on
$$
                  T_Y\mathcal C\ominus T_Y\mathcal O_*,\qquad
                                                       Y\in\mathcal O_* .
$$
To prove this, on a compact regular tube the probability densities with respect to $d\Sigma$ converge **uniformly** to the positive density (2) of Large boxes. This follows from (7), (10)–(12) there, since each eigenvalue lies in a fixed compact interval of positive masses. It is stronger locally than total variation. In that tube $\mathcal C$ has dimension $2n-d$ and the orbit dimension is $d$. Use nearest-orbit coordinates within $\mathcal C$ by writing a point with closest orbit point $Y$ as $Y+u+O(\|u\|^2)$ with $u$ in the indicated complement. In fact the correction can be taken perpendicular to $T_Y\mathcal C$, by solving $\mu=0$ there using the surjectivity of $d\mu_Y$. The whole displacement is then perpendicular to the orbit. The density Jacobian is $1+O(\|u\|)$, uniformly by compactness, and $W=\|u\|^2/2+O(\|u\|^4)$. Substitute $u=h_N^{-1/2}w$. Gaussian domination on the tube and exponential suppression off it give (3) and the claimed conditional Gaussian, including all fixed moments. In particular any positive divergent rate of $h_N$ is allowed **after** the first limit. For a fixed choice of rate this can be followed on one lattice sequence by adjoining the desired coordinate tests to the finite lists of Fields section 5.

## 3. Physical consequences

Use the same labels, difference stencils, transported invariant contractions and local pair subtractions of [Higgs fields](higgs_fields.md). The physical scalar background is now $q=g_0 Z_*/\ell$ with $g_0$ Haar on $G$. The conditional formulas for the propagators are unchanged. Their polynomial bounds and convergence on compact regular sets make the integration against $\nu_N^W$ valid by section 2. The added site term contributes no first-limit derivative against a SUSY profile at fixed $N$. Each field variation of a scalar in (1) has the extra factor $g/\rho$ multiplying a polynomially bounded coefficient and $Q\phi$ is independent of $g$ in lattice units. For a translation use $g\mathcal D_U\phi/\rho$ and the energy bound in Stability. The derivative and ghost contacts in the spin equations are unchanged. These statements use the order of limits in Fields, and (1) can explicitly break flavor and axial symmetries.

The Hilbert space in (11) of [Charges](higgs_charges.md#4-all-four-charges-and-the-vacuum-multiplicity) is now isometric to
$$
                            \mathcal H_{Z_*/\ell}^{\,G_{Z_*}} .         \tag{4}
$$
For example identify a section on $G/G_{Z_*}$ with the function obtained by pulling its value at $g_0 Z_*/\ell$ back by $g_0^{-1}$. This is an $L^2$ function on $G$ with right stabilizer covariance. The invariant subspace is the left-translation invariant part, hence consists of constants with stabilizer-fixed values by Haar averaging. This proves (4) without evaluating an arbitrary measurable section at a single point. All four charges reduce there and kill its unique vacuum. The invariant limiting correlations cluster. In fact at a given frame the connected cross-contractions of two fixed compact words decay to zero under large spacelike separation by the usual massive or massless free kernels. The two disconnected invariant readings are constant on the orbit. Projection therefore introduces no additional covariance. There are still massless tangent multiplets when $n>d$. This is a unique-vacuum statement, with no positive gap claim.

For example in $U(1)$ with $f\ge2$ pairs, defining metric, choose $Z_*=(q_*,p_*)$ with equal norms $m\ell/\sqrt2$ and $m>0$. Its stabilizer is trivial and $M(Z_*)=m^2\ell^2$. There is one massive vector multiplet of **prescribed physical mass** $m$ and $2f-1$ massless chiral multiplets. A polynomial pinning function for this example is
$$
   W(q,p)=\|s s^\dagger-s_*s_*^\dagger\|_{\rm HS}^2,
                    \qquad s=(q,\bar p).
$$
All components of $s$ carry the same unitary charge. Equality of the rank-one Gram matrices means equality up to one phase. This uses just a constant, quadratic and quartic terms. Equation (3) with its unit Hessian is for the squared-distance choice. For this Gram choice its right side must also be divided by the square root of the normal Hessian determinant of $W$ on the cone.


Indeed write $t=\|s_*\|^2=m^2\ell^2$. In the perpendicular tangent directions $\delta s$ the number $s_*^\dagger\delta s$ is real, since the orbit direction is $i s_*$. Differentiation gives the quadratic Hessian
$$
             4t\|\delta s\|^2+4\operatorname{Re}(s_*^\dagger\delta s)^2 .
$$
The radial vector lies in the cone tangent, so the determinant is $(8t)(4t)^{k-1}$. Here the real part in the formula is of the complex square and equals the ordinary square on the specified subspace. The orbit length is $2\pi\sqrt t$.

## 4. A tuning window for the original two coefficients

One can also leave (1) out and perturb the scalar counterterms in [Matching (3)](sqcd_matching.md#1-what-to-put-in-the-integrand). At side $N$ replace $I_j$ by $I_j+\delta_{j,N}$ with
$$
          N^4\rho^2\,\delta_{1,N}\to u,\qquad
          N^4\rho^4\,\delta_{2,N}\to v                                \tag{5}
$$
for any finite real $u,v$. These windows have widths $N^{-8/3}(\log N)^{1/3}$ and $N^{-4/3}(\log N)^{2/3}$ respectively. The fixed-box positivity and leading formulas hold with these new coefficients for all large $N$ since $I_2+\delta_{2,N}>0$. The resulting four-space law replaces $\nu_\infty$ of Large boxes by its normalized tilt
$$
        \exp\{2u\,\operatorname{tr} M(Z)-v\,\operatorname{tr} M(Z)^2\}
                                                            \,d\nu_\infty(Z).
                                                                        \tag{6}
$$
In particular the leading scale and the conditional masses and charges persist, and arbitrary such finite tilts have the same regular support. A smaller drift in both windows leaves the original law. No assertion that these are the only tunings possible is needed.

To check domination even at $v<0$, the proof of (13) in Large boxes gives the following strengthening. For any $B>0$ choose $A$ large. For all sufficiently large $N$ and $\lambda\ge A$, $N^4 R_\alpha(\rho^2\lambda)\ge B\lambda^2$ in its compact mass range. For $\rho^2\lambda\le1$ use the monotonicity of $x(1+\log(1/x))$ from $\rho^2 A$ instead of $\rho^2$, giving a lower coefficient tending to at least a fixed constant times $A$. Above one use $N^4\rho^4\to\infty$. The large mass bound (8) there gives the analogous estimate directly on the full product. Thus a fixed tilt with coefficients in a bounded set is absorbed by the common tail for large enough $A,N$. The angular integrability is unchanged. Changing variables as in Large boxes then proves (6) in polynomially weighted variation, also justifying the test and normalization steps in Fields.


## 5. An independent angular calculation for the Abelian Gram choice

At $U(1)$ with $f\ge2$ the radial variable $x=\|s\|^2$ in the continuum mixture has density proportional to $x^{2f-2}\exp(-x^3/(16\pi^2))\,dx$, by (2) of Large boxes and the area computation in [Limits section 10](sqcd_limits.md#10-checks-by-a-different-integration-order). The two unit directions in $\mathbb C^f$ are independently uniform. With $t=\|s_*\|^2$, set
$$
            C_*=\frac{|s^\dagger s_*|^2}{xt},\qquad
                 W=(x-t)^2+2xt(1-C_*).
$$
The angular variable $C_*$ is independent of $x$ and has the law of a product of independent
$$
                   {\rm Beta}(1,f-1),\qquad
                   {\rm Beta}(f-\tfrac12,f-\tfrac12)
$$
variables. To check this, by unitary rotations $C_*=|z_1+z_2|^2/4$ for the two complex first coordinates of independent unit vectors. Their arguments are independent uniform phases and the squared radii are Beta$(1,f-1)$ by normalized complex Gaussian sampling. With $(a)_j=\prod_{k<j}(a+k)$ starting at $k=0$, their phase average gives
$$
 \mathbb E C_*^j=4^{-j}\sum_{k=0}^j {j\choose k}^2
                  \frac{k!(j-k)!}{(f)_k(f)_{j-k}}
       =\frac{j!(f-\tfrac12)_j}{(f)_j(2f-1)_j}.
$$
For the last equality use the binomial convolution
$\sum_k {f+j-1\choose k}{f+j-1\choose j-k}={2f+2j-2\choose j}$
after clearing factorials, then split the $2j$ consecutive factors into even and odd. This proves the claim by polynomial density on the unit interval.

For $f=2$ each $z_i$ is uniform in the unit disk. Its sum density at radius $2\sqrt c$ is the area of the overlap of two disks at that separation divided by $\pi^2$. Thus the angular density for $C_*=c$ is
$$
                \frac8\pi\{\arccos\sqrt c-\sqrt{c(1-c)}\}.
$$
As $c\uparrow1$ it is asymptotic to $16(1-c)^{3/2}/(3\pi)$. Integrating this endpoint against $e^{-2hxt(1-c)}$ and the radial peak against $e^{-h(x-t)^2}$ gives
$$
           \lim_{h\to\infty}h^3\nu_\infty(e^{-h W})
                =\frac{3\, e^{-t^3/(16\pi^2)}}{16\sqrt2\,\pi^2 t^3}.
$$
This uses the angular coefficient times $\Gamma(5/2)$ and the radial density $3x^2 e^{-x^3/(16\pi^2)}/(16\pi^2)$. It agrees with (3) including the Gram Hessian and $\mathcal J_\infty=4\pi^6/3$ in this example. [The tests](check_higgs_selection.py) compare these angular moments exactly on finite ranges, the Laplace coefficient by Gaussian quadrature, and the spin congruence of section 1 on nonflat $SU(2)$ matrices.
