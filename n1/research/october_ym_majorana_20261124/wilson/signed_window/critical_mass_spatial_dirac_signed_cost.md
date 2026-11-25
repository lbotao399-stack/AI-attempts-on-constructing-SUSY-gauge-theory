# Signed Wilson normalization above the spatial Neumann coefficient

In the original thermal Wilson theory put $V=N^4$ and $\beta=4\log N/K$, $K>0$. At spatial momentum $p$ denote the three-axis free Wilson term by $W_s(p)=\sum_{i\;\mathrm{spatial\ axes}}(1-\cos p_i)$ and the squared free symbol by $D_s(p)=W_s(p)^2+\sum_{i\;\mathrm{spatial\ axes}}\sin^2p_i$. The one-slice transverse Maxwell covariance per polarization is $J(p)=[2W_s(p)(2W_s(p)+4)]^{-1/2}$. Define
$$
 b_*=
 8\int_{[-\pi,\pi]^3}J(p)\,
     \frac{5W_s(p)+D_s(p)/2}{2W_s(p)+D_s(p)}
                      \frac{d^3p}{(2\pi)^3}.
$$
For every fixed $0<b<b_*$ there is a constant $c>0$ such that, uniformly in the real masses $-b/\beta\le m\le0$,
$$
 0\le\log\frac{\displaystyle\int e^{-\beta E}
      \max_{0\le k\le6V}(c/\beta)^k F_k(m)\,dU}{Z_m}
                   =o(V/\beta^{5/2}).
$$
Here $F_k(m)$ is the complete undivided original comass, including all saturated singular configurations, and $Z_m$ is the signed vacuum. The threshold obeys $8G_4(0)<b_*<12G_4(0)<b_{\rm pole}$, with the Green function and one-loop coefficient of [the four-dimensional computation](critical_mass_dirac_maxwell_edge.md).

**A constrained spatial box.** Write $D_0=D_s+D_t$ for the spatial and temporal parts of the actual mass-zero Wilson operator, keeping its original spins and transports. In expressions without a momentum argument $D_s$ denotes this matrix. For fixed $0<q<1/2$ consider $W_s+qD_s^*D_s$ on a time slice. On an $l^3$-site cube keep the internal bond squares and only the Dirac rows whose six spatial neighbors lie in the cube. With cutoffs first taken to infinity at each fixed $l$, then $l\to\infty$, the twelve lowest box energies multiplied by $\beta$ converge in probability to a common constant
$$
 b(q)=8G_4(0)+8\int J(p)
       \left(3-\frac{D_s(p)}{2W_s(p)}\right)
       \frac{q W_s(p)}{W_s(p)+qD_s(p)}\frac{d^3p}{(2\pi)^3}.
$$
Indeed use the [spatial Maxwell tree expansion](critical_mass_spatial_maxwell_edge.md), choosing the spatially transverse lift with midpoint covariance $J(p)(I-\widehat p\widehat p^T/(2W_s))$, $\widehat p_i=2\sin(p_i/2)$. The [stationary variational proof](critical_mass_dirac_maxwell_edge.md) applies with three axes and $L$ restricted to the six spatial hops. To verify its boundary step here, the finite-variance minimizing edge field and its flux are stationary linear Gaussian multipliers of this absolutely continuous three-dimensional input. After removing $|\widehat p|<\epsilon$, its gradient and divergence-free flux have square-integrable vertex and two-cochain potentials, respectively. Restricting the first trial to the spatial cube gives the upper. Taking the divergence of just internal plaquettes for the second gives a dual orthogonal to all box gradients, with only $O(l^2)$ boundary rows changed. The omitted mean squares vanish as $\epsilon\downarrow0$. Finite-dimensional polarization on the original spin-color constants then gives the stated convergence.

In the stationary transverse gauge the gradient energy of a constant has mean $8G_4(0)$ times its squared norm. In the remaining minimization over a correction $\xi$, the variable part at $p$ is $W_s(p)\|\xi\|^2+q\|\widehat D_{s,0}\xi+LKv\|^2$, with $K_i=2A_i\times$ the linearized adjoint bond. The squared free Dirac symbol equals $D_s(p)I$. The spectral mean of $\|LKv\|^2/\|v\|^2$ is $8J(p)[\sum_i\cos^2(p_i/2)-\sum_i\sin^2 p_i/(2W_s(p))]=8J(p)[3-D_s(p)/(2W_s(p))]$. Completing the square yields $b(q)$. At $q\uparrow1/2$ it increases to $b_*$. The transverse expression is strictly positive on an open set, so $b_*>8G_4(0)$. Also $D_s(p)>2W_s(p)$ almost everywhere, since their difference is half the sum of pairwise products of $4\sin^2(p_i/2)$. The integrand ratio defining $b_*$ is therefore strictly smaller than $3/2$ almost everywhere. Finally $\int J(p)d^3p/(2\pi)^3=G_4(0)$.

**A scalar-in-spin contact lift.** Choose $q<1/2$ and $b<b_0<b_1<b(q)$. Choose fixed $\lambda_0,\lambda$ with $q<\lambda_0/(1+2\lambda_0)$ and $\lambda>\lambda_0>0$. On each slice let $P$ be the full low projection of $W_s+qD_s^*D_s$ up to $b_0/\beta$. Its spin partial trace $M=\operatorname{Tr}_{\rm spin}P$ is positive Hermitian on color and position. In the real adjoint color and site frame put
$$
 A=(C_0/\beta)I_{\rm spin}\otimes(M+\overline M)
$$
on that slice, using a fixed $C_0$ chosen below. This is a real positive, spin-independent, gauge-covariant lift. The inequality $P\le4I_{\rm spin}\otimes M$ follows by writing $P$ as a positive block Gram on the four spin coordinates and applying Cauchy–Schwarz to their sum. Thus $A\ge C_0P/(4\beta)$, $\|A\|\le 8C_0/\beta$ and $\operatorname{Tr}A=8C_0\operatorname{Tr}P/\beta$. Regard all slice lifts together as a time-diagonal matrix.

Put $\delta=-m$, $R=I+\lambda D_m$, $D'=D_mR^{-1}$. For all large $N$ this $R$ is uniformly accretive. In the [contact identity](critical_mass_contact_accretivity.md) multiply $\operatorname{Re}D'+A/2-tI$ by $R^*,R$, where $t=c_0/\beta$. On a vector $u$ use
$$
 \|A^{1/2}Ru\|^2\ge\tfrac12\|A^{1/2}u\|^2
                          -\lambda^2\|A\|\|D_mu\|^2,\qquad
 \|Ru\|^2\le2\|u\|^2+2\lambda^2\|D_mu\|^2 .
$$
The resulting lower form is at least $W-\delta+\lambda_0D_m^*D_m+A/4-2t$ for large $N$, since $\|A\|+t=O(\beta^{-1})$. One has $D_m^*D_m=D_0^*D_0-2\delta W+\delta^2I$. The temporal spin-projected shift is unitary, so $\|D_tu\|^2=2\langle u,W_tu\rangle$. Minimizing $\|v\|^2/2+\lambda_0\|D_su+v\|^2$ over arbitrary $v$ yields the exact lower $\lambda_0\|D_su\|^2/(1+2\lambda_0)$. Hence our lower form dominates
$$
 (1-2\lambda_0\delta)(W_s+qD_s^*D_s)+A/4-(\delta+2t)I .
$$
Choose $2c_0<b_0-b$ and $C_0>16(b+2c_0)$. Comparing to the lower $C_0P/(4\beta)$ for $A$ proves positivity on the two spectral pieces of the spatial form. We have proved $A+2tI\le2\operatorname{Re}(D'+A)$, retaining one single slice potential for every source degree.

**The positive comparison is an original one-slice transfer.** Define $H=(I+\lambda A)^{-1}A$, which is positive, real, scalar on spin and time diagonal. For the positively oriented comparison weight in [the contact contraction, (2)](critical_mass_contact_accretivity.md) one has the fieldwise exact identity
$$
 \frac{\operatorname{Pf}(CR)}{\operatorname{Pf}(C)}
         \operatorname{Pf}(C(D'+A))
      =\det(I+\lambda A)^{1/2}\operatorname{Pf}(C(D_m+H)).
$$
Indeed $(D'+A)R=(I+\lambda A)(D_m+H)$. To check signs, on an invertible field vary $A$ by a scalar factor from zero to one, replacing $H$ accordingly. The two expressions are real analytic with equal squares on this path and agree at zero by the contact Pfaffian identity, hence agree identically. Approximating singular fields by a scalar mass perturbation with $A$ held fixed gives the same equality at kernels. The determinant factor is a product of positive scalar multipliers over the original time slices. The contact contraction bounds the maximum of $(t^{-1}+\lambda)^{-k}F_k(m)$ by this same weight.

Interpolate from the original partition to the right side with a parameter $0\le\theta\le1$, replacing $H$ by $\theta H$ and raising the slice determinant multiplier to $\theta$. The canonical slice factor retains its two original pair shears and its complementary occupation factor at $B_\theta=1+m+W_s+\theta H$ on the one-particle occupation space. This uses that $H$ is spin independent and real; it has no pair-shear entries. All slices still define a positive neutral thermal transfer. Commutation of $H$ with $W_s$ is unnecessary: the complementary occupation factor on each particle degree is unitarily equivalent by Hodge duality (with conjugate coordinates) to the corresponding exterior power of $B_\theta$. Compare $B_\theta+sH$ by the positive congruence with $B_\theta^{1/2}$; its middle relative operator is $I+s B_\theta^{-1/2}H B_\theta^{-1/2}$. The product on any exterior sector is between $1$ and $\exp[s\operatorname{Tr}(B_\theta^{-1}H)]$ for $s\ge0$. Congruence, original shears, scalar weights and electric compression preserve this order. Since $B_\theta\ge(1+m)I$, $0\le H\le A$ and $\log\det(I+\lambda A)\le\lambda\operatorname{Tr}A$, differentiation of the positive thermal trace gives
$$
 0\le\partial_\theta\log Z_\theta
                 \le C_\lambda N\mathbb E_{\theta,\rm slice}\operatorname{Tr}A.
$$
The trace on the right can use the complete spin-color slice space, absorbing fixed multiplicities.

**Rank in the tilted slice.** Min–max on $W_s$ and the deterministic three-dimensional heat trace give $\operatorname{rank}P\le C(1+N^3\beta^{-3/2})$. Hence every fixed real bounded rooted spatial gauge tilt has its log pressure per site changed from the original interpolation parameter zero by at most $C\beta^{-5/2}$. The comparison holds pointwise through the occupation congruences and after adding that common gauge multiplier. The convex secants in [the signed spatial Maxwell argument](critical_mass_maxwell_signed_cost.md) therefore give the same spatial Maxwell limit for every sequence $m,\theta$. Fixed-box probabilities of negative real plaquettes tend to zero through the same bounded trace-defect test.

Tile the slice by fixed $l^3$-cubes. Mark a cube with constrained box ground energy at most $b_1/\beta$, adding uncovered sites. The preceding fixed-box limit and then $l\to\infty$ give vanishing expected marked fraction, uniformly along the interpolation. Dropping interbox bonds and boundary Dirac squares yields $(1-b_0/b_1)\operatorname{Tr}P\le\operatorname{Tr}(\mathbf1_{\rm marked}P)$. To bound the latter split each vector at $Q=\mathbf1_{[0,B/\beta]}(W_s)$ with fixed large $B$. The low term costs $2\operatorname{Tr}(\mathbf1_{\rm marked}Q)\le C_B\beta^{-3/2}|\mathrm{marked}|$ by the diagonal heat estimate; the high term costs $2b_0\operatorname{Tr}P/B$. Absorb it and take the two successive limits. Thus $\mathbb E_{\theta,\rm slice}\operatorname{Tr}A=o(N^3\beta^{-5/2})$. Integrating the trace derivative proves the claimed log cost, since $(t^{-1}+\lambda)^{-1}\ge c/\beta$ for any fixed $0<c<c_0$ eventually. Keeping degree zero gives the nonnegative lower. The result bounds the actual signed partition ratio on the stated strip and still permits its divergence with the cutoff.
