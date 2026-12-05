# A quadratic link estimate for the thermal Majorana Pfaffian

Issue #305, C14/C18, adjoint overlap. Input main `35deed18`. Li Botao, operator. OpenAI Codex, derivation. On the original thermal torus let $D_0=D(1)$ be the identity-link half-overlap, $V=N^4$ its site count, and $p(1)>0$ the corresponding oriented Majorana Pfaffian. The free temporal momentum is antiperiodic. The [free symbol](free_anchor.md) has smallest singular value at least $c/N$, and the fraction of its singular values at most $s$ is bounded by $C s^4$ for $0<s\le1$. In particular, with $q(p)$ its singular value at momentum $p$, both $V^{-1}\sum_{p\ {\rm thermal\ momenta}}q(p)^{-k}$ for $k=1,2$ are bounded independently of $N$ by layer integration.

In any gauge frame put $d^2=V^{-1}\sum_{e\ {\rm positive\ links}}\|\operatorname{Ad}U_e-1\|_{\rm HS}^2$, using the Hilbert–Schmidt norm on three real color coordinates. At every admitted field the massless vacuum density and the complete physical top density obey
$$
 p_0(U)\le p(1)e^{CVd^2},\qquad
 T_b(U)\le p(1)e^{C_r+CVd^2}.                                      \tag{1}
$$
Here $r=12\cdot32^4$ is the fixed terminal dimension, $N=32b$, and $b\ge3$. In the complex version put $U_e(z)=\exp(zX_e)$, with real traceless anti-Hermitian fundamental link logs $X_e$, and use $\exp(-zX_e)$ on backward bonds. There is a fixed $d_*>0$ such that $\max_e|X_e|\le d_*$ gives, throughout $|z|\le4$,
$$
 \log\left|{\operatorname{Pf}(CD(U(z)))\over\operatorname{Pf}(CD_0)}\right|
 \le C\sum_{e\ {\rm positive\ links}} |X_e|^2 .                       \tag{2}
$$
At zeros, the logarithm in this upper inequality has value $-\infty$. No lower bound on an interacting Dirac singular value enters.

### Linear trace and quadratic remainder

Use the [November overlap definition, lines 52–63](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L52-L63). Write $H,H_0$ for its Hermitian Wilson kernel and its free value. The admitted support has a uniform Wilson gap and a uniform upper norm by the [plaquette inequality](plaquette_low_mode_count.md). Choose a fixed contour enclosing only the positive spectra of both. At complex links in (2), the finite Wilson stencil gives $\|H(z)-H_0\|\le C\max_e |X_e|$ on the disk. Choose $d_*$ to retain uniformly bounded resolvents on the same contour and on a contour around the negative cluster. The holomorphic overlap is the same formula with the positive Riesz projector in place of the real projector. On the real axis this agrees with the original overlap and charge skew symmetry extends throughout the disk.

For the real estimate use $d$ above; for the complex estimate in this proof use $d^2=V^{-1}\sum_e|X_e|^2$. Write $R,R_0$ for the resolvents $(\zeta-H)^{-1},(\zeta-H_0)^{-1}$ on the contour, and $\delta H=H-H_0$. If $v$ is a normalized single-momentum plane wave with a unit spin-color polarization, each changed Wilson hop and its adjoint on $v$ have norm at most $Cd$. Indeed its site amplitudes have squared norm $1/V$ and the forward and backward changes use the same bond sum. On the complex disk the chord of each adjacent transporter and its inverse is at most $C|X_e|$. The free matrices $R_0,R_0^*,D_0^{-1}$ and spin chirality preserve momentum, and $D_0^{-1}$ there has norm $q(p)^{-1}$. The identity $R-R_0=R\delta H R_0$ integrated around the contour therefore yields
$$
 \|(D-D_0)D_0^{-1}\|_{\rm HS}^2
 \le Cd^2\sum_{p\ {\rm thermal\ momenta}}q(p)^{-2}\le CV d^2.
$$

Expand instead $R-R_0=R_0\delta H R_0+R_0\delta H R\delta H R_0$. In a diagonal plane-wave matrix element of the second term, with the external chirality and $D_0^{-1}$ inserted, apply one changed hop to the ket and the adjoint of the other to the bra. This bounds the summed trace by $Cd^2\sum_p q(p)^{-1}$. In the first term all free factors are the identity on color. After the color trace each forward or backward hop contributes its phase, a bounded spin multiplier times $q(p)^{-1}$, and the site average of $\operatorname{tr}(\operatorname{Ad}U_e^{\pm1}-1)$. For a real orthogonal adjoint rotation its trace deficit is exactly half the squared Hilbert–Schmidt chord. For a complex rotation $\exp(\pm z\operatorname{ad}X_e)$, the generator has trace zero, and its exponential series from order two is bounded in trace modulus by $C|X_e|^2$. The thermal seam sign is included in the free momentum phases. After the contour integral this proves
$$
 \left|\operatorname{Tr}[(D-D_0)D_0^{-1}]\right|\le CVd^2.              \tag{3}
$$

For every finite complex matrix $A$,
$$
 \log|\det(1+A)|\le\operatorname{ReTr} A+\tfrac12\|A\|_{\rm HS}^2 .
$$
For invertible $1+A$ apply $\log x\le x-1$ to its squared singular values and sum, using $\operatorname{Tr}[(1+A)^*(1+A)-1]=2\operatorname{ReTr} A+\|A\|_{\rm HS}^2$. A singular matrix satisfies the upper bound as well. Take $A=(D-D_0)D_0^{-1}$ and use the Pfaffian square. For the physical top add $tQ_b^*Q_b D_0^{-1}$ to $A$, where $Q_b$ is the original coisometry and $t=(bc_b)^{-1}$ with $c_b=(1-b^{-1})/2$. This addition has rank at most $r$ and norm at most $tN/c\le C$, so its trace costs at most $C_r$ and the squared Hilbert–Schmidt norm of the sum costs at most $2\|A\|_{\rm HS}^2+C_r$. The physical prefactor $c_b^{r/2}\le1$. Gauge changes transport both terminal rows and the free comparison frame consistently; the determinant estimate needs only the coisometry of the transformed rows. This proves (1) and (2), including any source-saturated exact kernels.

On the shell $E=S_W/4\le A_0V/\beta$, the [translated-cell gauge](running_overlap_spectral_density.md) has $d^2\le C_{A_0}\beta^{-1/3}$. Off it the pure-gauge probability is at most $e^{-aV}$ for arbitrary fixed $a$ on choosing $A_0$ sufficiently large. Use $T_b,p_0\le1$ there and $p(1)\ge 2^{-12V}$. Thus both $Z_T/(p(1)Z_1)$ and $Z_0/(p(1)Z_1)$ are at most $\exp(C_r+CV\beta^{-1/3})$. Here $Z_1$ is the original pure-gauge partition, $Z_0$ the massless partition and $Z_T$ the complete top integral. A lower estimate for $Z_0$ is required to divide the two.
