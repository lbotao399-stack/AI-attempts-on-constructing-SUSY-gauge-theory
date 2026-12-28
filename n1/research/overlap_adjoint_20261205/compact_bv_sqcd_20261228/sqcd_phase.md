# The meson angle, the index and a chiral word in fundamental SQCD

Let $G=SU(N)$ with $1\le f\le N-2$ defining pairs, $d=N-f$, $H=SU(d)$, zero superpotential, and use the original scalar hopping and D potential. Take the smooth simultaneous collar for the large and restricted representations of [Common index](common_index.md), with four AP axes and even side. The signed topological number $\kappa$ is the fundamental half-overlap index with the sign of that note. For either $SU(k)$ the adjoint index is $2k\kappa$ and that of the realification of $f$ defining copies is $2f\kappa$. At the unbroken links the extra fixed components of the defining representation have zero index. Take $y_+=y_-=y>0$.

## 1. Exact phase, including the sign

Write $q=(Q,\widetilde Q)$ for a D-flat principal point and $P=\widetilde Q^\dagger$. In frames with the common range in the first $f$ rows write $Q_0,P_0$ for the nonsingular square matrices in these rows. By [Mesons (1)](mesons.md),
$$
           S=Q_0 Q_0^\dagger=P_0 P_0^\dagger,\quad
           M=P_0^\dagger Q_0,\qquad
           U_Q=S^{-1/2} Q_0,\quad U_P=S^{-1/2}P_0 .
$$
The singular values of $M$ are the eigenvalues $s_i$ of $S$. At any links in $H$ the character of [Paired mass (5)](paired_mass.md) is
$$
                \boxed{\displaystyle
        \Phi_q(h)=\left(\frac{\det M}{|\det M|}\right)^{-\kappa(h)}.} \tag{1}
$$
The positive singular values of $B_q$ on the nonfixed part of $\mathfrak m$ are $\sqrt{s_i/2}$, each on the realification of one defining $H$ column. The metric on the Lie algebra is $-2\operatorname{Re}\operatorname{tr}$.

Indeed a real off-diagonal generator between the two color blocks has lower block $Z$, upper block $-Z^\dagger$, and squared norm $4\operatorname{tr}Z^\dagger Z$. Its orbit image in the two matter copies is $(ZQ_0,P_0^\dagger Z^\dagger)$ and has squared norm $2\operatorname{tr} Z S Z^\dagger$. In complexifying one may vary $Z$ and $Z^\dagger$ independently. The real reference identification on this block can take $Z$ to $\sqrt2(Z,Z^\dagger)$ in these coordinates. The polar isometry $S_q=L_q B_q^{-1}$ instead gives $\sqrt2(ZU_Q,U_P^\dagger Z^\dagger)$. Thus $U_q$ in Paired mass acts on the two multiplicity spaces by right multiplication by $U_Q^\dagger$ and left multiplication by $U_P$. Each defining and dual copy has index $\kappa(h)$, since the quadratic trace forms agree. Taking the determinant per zero-mode multiplicity gives
$$
        (\overline{\det U_Q}\det U_P)^{\kappa(h)}
           =(\overline{\det M}/|\det M|)^{\kappa(h)} .
$$
All remaining tangent and normal coordinates are fixed by $H$ and have free AP kinetics. Their character is one. This proves (1), including for $d=2$ when the defining and dual are equivalent. The determinant computation did not assume inequivalence.

## 2. The microscopic chiral selection

Write $\mathsf M_x=\widetilde Q_x Q_x$ for the **unscaled** meson of the original integration variables. At one site put
$$
     \mathcal S_{\pm}(x)=
       \tfrac12\sum_a L_\lambda^a(x)^T C P_\pm L_\lambda^a(x),\qquad
                L_\lambda=\lambda+\chi_\lambda .
$$
Use ordered products of $\mathcal S_\pm(f_i)=\sum_x f_i(x)\mathcal S_\pm(x)$, with ordinary multiplication in the original doubled exterior algebra. We use nonnegative continuous profiles sampled on the unit torus for positivity statements. In the following all exponents are nonnegative integers. With either the original vertex or [Unit mass (1)](unit_mass.md), the undivided integral of
$$
                      (\det\mathsf M_x)^j
                                 \prod_{i=1}^{r}\mathcal S_+(f_i)   \tag{2}
$$
vanishes on each gauge background unless
$$
                          \kappa=j,\qquad r=(N-f)j.                \tag{3}
$$
This fixed-link statement includes the scalar integral. The analogous word with conjugate mesons and $\mathcal S_-$ requires $\kappa=-j$, $r=(N-f)j$. Several determinants at different sites have the same rule.

To see this, apply constant axial rotations through $\theta_\lambda,\theta_\psi$ on the respective **summed** columns on the positive chirality and their conjugates on the negative. Multiply the entire complex scalar by $e^{i(\theta_\lambda+\theta_\psi)}$. These are symmetries of the stated actions and the scalar Jacobian is one. Use the full kinetic-preserving lifts of [Axial Ward (2)](axial_ward.md). The two top-coefficient multipliers are $e^{i(2N\kappa\theta_\lambda+2f\kappa\theta_\psi)}$ as in [Paired mass (4)](paired_mass.md). Comparing with the insertion multiplier $e^{i[(2fj+2r)\theta_\lambda+2fj\theta_\psi]}$ for all real angles proves (3). The identity is an integer selection, not merely a congruence. An ordinary product of uncentered principal-gluino bilinears need not satisfy it.

In the **unbroken** pure $H$ theory write $\mathcal S_{H,\pm}$ for the same summed bilinear on its adjoint, and $I_H(h;\mathcal O)$ for its undivided normalized-algebraic Gaussian at fixed links with an insertion. At $r=dj$, the coefficient
$$
                   B_{H,j}(h)= I_H\left(h;
                           \prod_{i=1}^{dj}\mathcal S_{H,+}(f_i)\right)
                                                                    \tag{4}
$$
is exactly the one in [Chiral sectors (2)](simple_chiral.md). In fact on each spin doublet $\tfrac12 L^T C P L$ is decomposable with square zero. Exponentiate all the insertions then integrate the independent auxiliary pair. On one line the result is $1+u(\tfrac12\lambda^T C P\lambda-1)$ by its $-C$ covariance. The product in the question is the coefficient of the product of **distinct profile parameters** in that exponential. No factor of $(dj)!$ is to be added. Thus (4) is nonnegative, vanishes unless the adjoint kernel is minimal with the required chirality and is positive on the sets of [Complement (1)](complement_kernel.md) for sufficiently fine lattices and the stated profiles positive on open sets. This last statement uses the compressed-profile bound and the mixed determinant in Chiral sectors. For $j=0$ take the empty Pfaffian.

## 3. Keeping full-color bilinears

On an $H$ link background with constant scalar $q$ and the pair masses of Paired mass, $\mathcal S_+$ splits into the unbroken and broken sums. **Any nonempty product of just the positive broken sums integrates to zero** in the heavy and fixed matter sector, even on topological links. To see this take opposite axial generators on the broken gluino and all matter. Their indices agree because $W_{\mathbb C}\simeq\mathfrak m_{\mathbb C}\oplus\mathbb C^{f^2}$ as $H$-modules. The mass row is invariant and the two Jacobians cancel. Every positive broken bilinear has charge two for this rotation. This proves the statement without projecting a factor out of a singular spin integral. The unbroken sums may be held fixed. The same proof holds for negative chirality, and mixed chirality can instead have heavy contractions. This exact observation lets one measure (2) on the original full-color fields.

For example under the normalized vertex take $j\ge1$ and the product of $dj$ positive sums, and multiply by $(\det(t\mathsf M_x))^j$. In the soft limit the normalized answer is
$$
 \boxed{\displaystyle
     (2V)^{-fj}\prod_{i=1}^f\frac{\Gamma(i+j)}{\Gamma(i)}
          \ \frac{\int_{H^{4V}}\mathcal W_g(h) B_{H,j}(h)\,dh}
                       {\int_{H^{4V}}\mathcal W_g(h) p_{\mathfrak h}(h)\,dh} .}
                                                                    \tag{5}
$$
The limit is positive under the conditions of (4). Indeed [Unit mass (3)](unit_mass.md) and (6) there apply with these bounded spin rows. At leading order the scalar becomes the constant $q$ in the Yukawa block. By the preceding argument only unbroken insertions remain. The numerator selects $\kappa=j$ and the factor $(\det M)^j$ cancels (1), leaving $|\det M|^j$. The denominator selects $\kappa=0$. By [Mesons (3)](mesons.md), the singular values are the eigenvalues of $Z Z^\dagger/(2V)$ for a square complex standard Gaussian. Gram–Schmidt gives independent squared lengths of shapes $f,f-1,\ldots,1$, yielding the displayed moment. This calculation also follows by the Laguerre integral. The case of conjugate mesons uses the negative-chirality version of (4).

Without the meson factor the same-chirality product on its own vanishes, exactly as (3) requires. Under the original vertex the scaled word of (5) has limit zero for $j>0$. Its **unscaled** counterpart (2) has a different, finite nonzero limit, proved in [Original chiral limit](sqcd_pole.md). Neither result is an assertion about holomorphic independence of a renormalization scale.
