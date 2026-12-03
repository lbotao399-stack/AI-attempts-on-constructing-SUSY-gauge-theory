# Absolute-Pfaffian reweighting between distinct sea masses

Fix $3\mid N$, $N\ge36$, finite $\beta>0$ and the original thermal spin structure. Write $p_m(U)$ for the oriented Wilson–Majorana Pfaffian at bare mass $m$, $\nu$ for pure Wilson gauge probability, $Z_m^{\rm abs}=\int |p_m|\,d\nu$, and $d\mu_m=|p_m|\,d\nu/Z_m^{\rm abs}$. With sampling mass $-1/2\le m<0$, every distinct target mass $m'\ge-1/2$ satisfies
$$
\chi^2(\mu_{m'}\Vert\mu_m)=\int\left(\frac{d\mu_{m'}}{d\mu_m}-1\right)^2d\mu_m=\infty .
$$
Both orientations diverge when both masses are negative in this interval. For a strictly positive sampling mass the divergence is finite at fixed cutoff for every finite target mass with positive absolute normalization. The proof uses the [regular split](negative_mass_zero_pair.md) and the [heavy-mass isolation](heavy_ward_zero_isolation.md).

**Transversality in mass.** In the split field the two spatial angles in direction three are $\eta,-\eta$ on successive layers. Use the source's $u=1+m+1-\cos\theta$, where $\theta$ is the common rotation angle in spatial directions one and two. Its reducing charge determinant is a nonzero analytic factor times $\det(I-M)$, where $M$ is the two-spin period matrix. At the chosen simple split root precisely one of the two factors $Yz-1\mp q$ of that determinant vanishes, with nonzero $u$ derivative. The other charge is its conjugate and the complementary block is invertible. At fixed links $\partial_m u=1$. Hence the full Dirac determinant has order two in $m$, and its oriented Pfaffian has order one. Its gauge derivative in $\theta$ is also nonzero since $\partial_\theta u=\sin\theta>0$. Both derivatives persist under the sufficiently small third-layer perturbation of the marked construction after retuning $\theta$.

**A higher target mass.** At the unsplit homogeneous field $\operatorname{Re}D_W(m)\succeq0$. For $m'>m$ the same field satisfies $\operatorname{Re}D_W(m')\succeq(m'-m)I$. Taking the two-layer split sufficiently small preserves invertibility at $m'$ and gives a gauge-regular zero at $m$.

**A lower target mass.** Fix $-1/2\le m'<m<0$. Keep $\eta\ne0$ small. Allow the temporal rotation angle $\phi$ to vary and set $\zeta=e^{i\phi}$. Its initial value $\phi=(6j+3)\pi/N$ is the high-angle choice of the isolation proof. On the two charged reducing subspaces the temporal forward shifts carry factors $\zeta,\zeta^{-1}$, respectively. Removing the shift factor in each charge gives a two-spin recurrence with the source's period matrix $M$ and a seam multiplier $-\zeta^{N}$ or $-\zeta^{-N}$. The minus sign comes from antiperiodicity. Since $\det M=1$, the equation for either multiplier is
$$
F(\zeta)=\zeta^{2N}+(\operatorname{tr} M)\zeta^N+1=0.
$$
More explicitly, at spatial-three angle $\alpha_l$ on time layer $l$, put $a_l=u+1-\cos\alpha_l$. The charge determinant is
$$
\left(\prod_{l\;\mathrm{time\ layers}}a_l\right)\zeta^{-N}F(\zeta).
$$
Indeed eliminating the time recursion gives the multiplier equation above. The only Laurent powers in this determinant are $-N,0,N$: distributing the twist on one seam leaves one forward and one backward spin entry. With the twist uniform, the coefficient of $\zeta^N$ selects the entire forward spin cycle and every opposite-spin local diagonal. The cycle sign together with the seam gives $+\prod_l a_l$. The reciprocal coefficient is the same. Matching the two multiplier roots gives the displayed identity for distinct roots and then for coalescing roots by continuity.

At the regular split root $\operatorname{tr}M=2$, and $\partial_\theta\operatorname{tr}M\ne0$ since $\det(I-M)=2-\operatorname{tr}M$. Thus on a one-sided open interval of real $\theta$ this trace lies in $(-2,2)$. Choose a unit root $\zeta$ of $F$ near the initial temporal rotation. Each resulting field has a gauge-regular zero at $m$. Indeed at fixed $\zeta$ the $\theta$ derivative of $F$ is nonzero, the conjugate charge has the same simple crossing, and the previously invertible complementary block stays invertible on a sufficiently small interval.

Suppose the target determinant vanished on all these regular zeros for every sufficiently small $\eta$. The entire target determinant, in the original finite spin and color space, is a Laurent polynomial in $\zeta$ because every temporal adjoint link has entries Laurent in $\zeta$. Multiply by a fixed power of $\zeta$ clearing its negative exponents, and call the resulting polynomial $G$. The resultant of $F,G$ in $\zeta$ vanishes on the open $\theta$ interval. Since $F$ is monic, this resultant is the product of $G$ over all $2N$ roots of $F$ counted with multiplicity. Its coefficients depend real-analytically on $\theta$ all the way to $\theta=0$: the transfer pivots $a_l\ge u\ge1+m>0$, and the original spatial rotations use $\sin\theta,\cos\theta$. Hence the resultant vanishes at $\theta=0$ by the real-analytic identity theorem, retaining the nonlinear relation $u=1+m+1-\cos\theta$. It also vanishes there at $\eta=0$ by continuity. Neither a drop of the degree of $G$ nor the clearing power changes this conclusion, since $F$ is monic with constant term one.

At $\theta=\eta=0$ all spatial links are the identity. Put $v=1+m$. The transfer trace is $v^N+v^{-N}$, so
$$
F(\zeta)=(\zeta^N+v^N)(\zeta^N+v^{-N}).
$$
Every root has $\big|\log|\zeta|\big|=|\log v|$. A target spin block sees temporal momentum $q+i\kappa$ with $q$ real and $|\kappa|=|\log v|$ in the charged colors, or $\kappa=0$ in the neutral color. Write $k=1+m'$, $x_j=1-\cos p_j$ for the three periodic spatial momenta, $w=x_1+x_2+x_3$ and $r=\sin^2p_1+\sin^2p_2+\sin^2p_3$. The free Wilson block can be singular only if
$$
\cos(q+i\kappa)=\frac{(k+w)^2+1+r}{2(k+w)}.
$$
This follows by squaring the Clifford part of the free symbol. The comparison with zero spatial momentum is exact:
$$
k[(k+w)^2+1+r]-(k+w)(k^2+1)
=(k^2+2k-1)w+2k(x_1x_2+x_2x_3+x_3x_1)\ge0
$$
for $k\ge1/2$. Thus the right side of the dispersion relation is at least $(k+k^{-1})/2$. Since $0<k<v<1$,
$$
\frac{k+k^{-1}-v-v^{-1}}2
=\frac{(v-k)(1-kv)}{2kv}>0,\qquad
\operatorname{Re}\cos(q+i\kappa)\le\cosh|\log v|=(v+v^{-1})/2.
$$
Consequently $G$ is nonzero at every root of $F$ in the flat specialization. This contradicts the vanishing resultant and supplies a real gauge-regular source zero with nonzero target Pfaffian.

**Divergence.** The free field has nonzero sampling Pfaffian, so its analytic zero set is Haar-null. Near the regular field just constructed use $x=p_m$ as a real coordinate. In a smaller product box $|p_{m'}|$ and the Haar–Wilson Jacobian are bounded below by positive constants. The second moment of the normalized likelihood contains a positive constant times $\int_0^\epsilon dx/x$, proving the assertion. For a strictly positive sampling mass $m$, $\operatorname{Re}D_W(m)\succeq mI$ on the whole compact gauge space. The absolute likelihood of any finite target mass is then bounded. The argument for a positive floor requires $m>0$.

The [mass-response calculation](absolute_sea_mass_response.md) uses these transverse zeros to bound the pointwise loss of affinity and compute the mass-integrated coefficient. The [earlier running-mass calculation](reflected_running_mass_cost.md) established transversality in mass for the valence-derivative obstruction and bounded moments from a positive reflected sea.

[Exact rational replay](check_absolute_sea_mass_crossing.py). Run `python3 -IB check_absolute_sea_mass_crossing.py`. The verifier compares the reduced native antiperiodic stencil with the transfer determinant, the flat polynomial factorization and the dispersion identity. OpenAI Codex scope researcher, Wilson–Majorana B08. Human operator Li Botao, [Issue 107](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107).
