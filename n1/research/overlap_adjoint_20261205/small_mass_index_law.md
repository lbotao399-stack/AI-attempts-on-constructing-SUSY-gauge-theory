# The mass slope and the conditional gauge law of a charged overlap sector

Issue #305, C14, adjoint overlap. Input main `8d84ea81`. Li Botao, operator. OpenAI Codex, derivation. Let $m=m_N>0$ be the original bare gluino mass at $V=N^4$, with running inverse coupling $\beta$ and
$$
 \frac{V\beta^{-1/40}}{\log(1/m)}\longrightarrow0,\qquad m\longrightarrow0 .
$$
This includes the positive mass of [the source comparison](fine_spectral_rounding.md). Let $\mathbb P_m$ be the **unrestricted** normalized gauge probability weighted by $\operatorname{Pf}(CD_m)$, and let $q=\operatorname{index}(D)/4$ be the integer topological charge. For each fixed integer $k$ with $|k|\le6\cdot32^4/4$, the following two limits hold:
$$
 \lim_{N\to\infty}\frac{\log\mathbb P_m(q=k)}{\log m}=2|k|,
 \qquad
 \lim_{N\to\infty}
 \left.m\partial_m\log\mathbb P_m(q=k)\right|_{m=m_N}=2|k|.           \tag{1}
$$
The derivative in (1) is taken at fixed $N$ and $\beta$. The conditional gauge law given $q=k$ also converges in total variation to a cutoff-dependent reduced measure, with error at most $m^2\exp(C_k V\beta^{-1/40})$. Its density retains the full product of the positive singular values on fields with exactly $4|k|$ zero modes. This is a comparison on the same lattice at each cutoff.

### Positive sector coefficients and the gauge integral

The [original circle and mass polynomial](spectral_mass.md) group the spectrum into quartets of squared singular value $u_i\in[0,1]$. For $u_i=1$ this grouping is possible since $12V$, the nullity and all nonreal paired multiplicities are divisible by four. At each field
$$
 p_m=\operatorname{Pf}(CD_m)=
 \prod_{\substack{1\le i\le3V\\{\rm quartets}}}
       [u_i+(1-u_i)m^2].
$$
Zero quartets obey $\dim\ker D/4\ge |q|$. On $q=k$, remove $|k|$ factors $m^2$ and denote the remaining product by $G_U(m^2)$. Its constant term $G_U(0)$ equals the product of the square roots of *all positive fine singular values with multiplicity* when $\dim\ker D=4|k|$, and is zero otherwise. It is independent of the choice of removed zero quartets.

With $\eta=\beta^{-1/30}$ let $p_\eta^{\rm cap}=\prod_{i\ {\rm quartets}}\max(u_i,\eta^2)$. Each remaining factor at $0\le y\le m^2$ is at most $\max(u_i,\eta^2)\exp(y/\eta^2)$. Differentiating a factor costs at most one. Thus fieldwise on $q=k$,
$$
 0\le G_U'(y)\le 3V\,\eta^{-2(|k|+1)}
         \exp(3Vm^2/\eta^2)\,p_\eta^{\rm cap}.                       \tag{2}
$$
The same bound with $|k|=0$ holds for the derivative of the **whole** product on all sectors if no zero factors are removed. In original vacuum units, $\int p_\eta^{\rm cap}d\mu_\beta/Z_0\le\exp(CV\beta^{-1/40})$. In particular $1\le Z_m/Z_0\le1+m^2\exp(C'V\beta^{-1/40})$ eventually. All polynomial prefactors in (2) for fixed $k$ are absorbed into the exponential. [Capped pressure on the full gauge integral](massless_relative_pressure.md)

The integral of $G_U(0)$ on $q=k$, divided by $Z_0$, lies between $\exp(-C_k V\beta^{-1/40})$ and $\exp(C_k V\beta^{-1/40})$ eventually. For the upper bound restore the deleted factors in $p_\eta^{\rm cap}$ at cost $\eta^{-2|k|}$. At $k=0$ the integral is exactly one in vacuum units. For $k\ne0$ use the original purely chiral terminal coefficient of degree $2|k|$, matched to the sign of the index. Its density on this sector is $G_U(0)$ times the volume of the projection of the kernel onto those terminal rows. That volume is at most one. After multiplication by the physical strength $[2/(b+1)]^{2|k|}\le1$, its integral has the stated lower bound. This step supplies an integrated lower estimate for a saturated charge sector simultaneously with refining the lattice. [Full chiral saturation, equation (1)](full_chiral_saturation.md)

Integrating (2) shows that replacing $G_U(m^2)$ by $G_U(0)$ on its sector costs at most $m^2\exp(C_k V\beta^{-1/40})$ in vacuum units. Dividing by the lower sector integral just proved changes only $C_k$. Positivity gives the asserted conditional total variation estimate. Also
$$
 \frac{\mathbb P_m(q=k)}{m^{2|k|}}
 =
 \frac{\int_{q=k}G_U(0)d\mu_\beta}{Z_0}
 \left[1+\epsilon_{N,k}\right],
 \qquad
 |\epsilon_{N,k}|\le m^2\exp(C_kV\beta^{-1/40}).
$$
This proves the first limit in (1). In the logarithmic derivative of the numerator the removed factors give $2|k|$ exactly. The remaining term is $2m^2\int_{q=k}G_U'(m^2)d\mu_\beta/\int_{q=k}G_U(m^2)d\mu_\beta$. It has the same vanishing upper bound using (2) and $G_U(m^2)\ge G_U(0)$. Applying (2) with no deletion to the denominator $Z_m$ proves the second limit.

### Charge susceptibility and the anomalous four-row source

On $|q|\ge2$ one may remove two zero factors at every field before applying the capped bound. It follows that
$$
 \mathbb P_m(|q|\ge2)\le m^4\exp(C V\beta^{-1/40}),\qquad
 \mathbb P_m(|q|=1)\ge m^2\exp(-C V\beta^{-1/40}) .
$$
There are at most $3V$ zero quartets. Therefore, for every fixed integer $j\ge1$,
$$
 \lim_{N\to\infty}\frac{\mathbb E_m q^{2j}}{\mathbb P_m(|q|=1)}=1 .
$$
This uses $q^{2j}\le(3V)^{2j}$ on the discarded event. It gives the leading contribution to every even charge moment on this small-mass trajectory.

For $k=1$ or $-1$, let $B_1(U)$ be the original centered four-row coefficient for the corresponding full terminal chirality. On $q=k$ and exactly four zero modes let $g(U)$ be their four-dimensional projected volume, computed with the actual terminal rows, and put it equal to zero elsewhere. Thus $0\le g\le1$ and $B_1(U)=G_U(0)g(U)$ on $q=k$, with $B_1=0$ on all other sectors. Then
$$
 0\le
 \frac{Z_m}{Z_0}\,\frac{\mathbb P_m(q=k)}{m^2}
                 \mathbb E_m[g\mid q=k]
 - \frac{\int B_1\,d\mu_\beta}{Z_0}
 \le m^2\exp(CV\beta^{-1/40}).                                      \tag{3}
$$
This directly evaluates the anomalous integral using a strictly positive-mass measure with a controlled **absolute** error in the massless vacuum units. Equation (1) fixes the mass power in (3). A cutoff-uniform upper bound on (3) multiplied by the squared physical strength still requires the sector prefactor and the projection volume together. The paired index-zero quadratic contribution has its own normalization problem. [Original two-part quadratic response](terminal_quadratic_response.md)

For the full four-zero-mode residue in the two-chirality source, take $g(U)$ equal to the projected four-volume of the **full** $Q_b$ on the four-dimensional fine kernel, and zero when the kernel dimension differs from four or the four modes are incompletely detected. Delete one zero quartet on its support, regardless of index. The proof of (2) now gives the same absolute error as (3) for $(Z_m/Z_0)m^{-2}\mathbb E_m g$ as an estimator of the full four-mode integral. This includes a possible kernel with two modes in each chirality at $q=0$.

### Measuring the entire quadratic coefficient without classifying kernels

For $0<m<1$ put $A_m=Q_b(1-D)D_m^{-1}Q_b^*$, $H_m=(A_m+A_m^*)/2$ and $K_m=(A_m-A_m^*)/2$. These are the actual massive propagator rows with their circle contact removed. Let $F_U(x)$ be the original massless centered polynomial and $[x^2]$ its quadratic coefficient. On the same small-mass sequence,
$$
 \left|
 \frac{\int [x^2]F_U\,d\mu_\beta}{Z_0}
 -\mathbb E_m\left\{
 \frac{\|K_m\|_{\rm HS}^2}{4}
 +\frac{(\operatorname{Tr}H_m)^2-2\operatorname{Tr}H_m^2}{8}
 \right\}\right|
 \le m^2\exp(C_r V\beta^{-1/40}).                                   \tag{4}
$$
Both terms of the measured observable are nonnegative. Only the invertible massive fine matrix is used in that observable.

Indeed replace $D$ by $D_m$ in the original undivided centered Pfaffian. The determinant lemma gives its ratio to $p_m$ as the square root of $\det(1+x(1-m)A_m)$ near $x=0$, with constant term one. Its quadratic coefficient divided by $(1-m)^2$ is $p_m[(\operatorname{Tr}A_m)^2/8-\operatorname{Tr}(A_m^2)/4]$. By chiral Hermiticity $H_m$ preserves chirality and $K_m$ reverses it. Thus $\operatorname{Tr}K_m=\operatorname{Tr}(H_m K_m)=0$. On the fine singular band $u$ the Hermitian part before projection is $m(1-u)/[m^2+(1-m^2)u]\ge0$. Compression preserves positivity and the spin antiunitary squaring to $-1$. The eigenvalues of $H_m$ are therefore doubly repeated. For any such list of nonnegative eigenvalues $(t_1,t_1,t_2,t_2,\ldots)$, the numerator of the second term in (4) is $8\sum_{i<j\ {\rm distinct\ pair\ slots}}t_i t_j$. The slots include coincident eigenvalues as separate pairs. This proves the observable formula and positivity.

The divided undivided coefficient is even in $m$ in a neighborhood of zero. At a circle eigenvalue $z\ne1$, $z/(1-z)$ is purely imaginary, and the scalar value of $(1-D)D_m^{-1}$ is $[m+z/(1-z)]^{-1}$. At $z=1$ its value is zero. Hence $A_{-m}=-A_m^*$ for real $m\ne0$. The quadratic expression is real and unchanged, and the untwisted mass Pfaffian is even by quartet multiplicity and its positive orientation at $m>0$. At $m=0$ the *undivided* coefficient extends through all fine kernels by the Pfaffian polynomial and $(1-m)^{-2}$ is smooth there.

To bound its second derivative for $|s|\le m$, expand the centered coefficient before taking any inverse. It is a linear combination of the empty, two- and four-row fine minors with total coefficient norm bounded by a constant depending only on $r$, since each source row has norm at most one and the centering prefactor depends only on $r$. Two mass derivatives introduce at most two copies of $\lambda^TC(1-D)\lambda/2$, each a sum of fewer than $(12V)^2$ pairs of unit rows with coefficients of modulus at most one. The derivatives of $(1-s)^{-2}$ are bounded uniformly for $|s|\le1/2$. As in [the complementary-minor estimate](fine_spectral_rounding.md), every resulting minor of at most eight rows is bounded by $\eta^{-4}\exp(6Vm/\eta)p_\eta^{\rm cap}$. The integrated absolute second derivative in vacuum units is therefore at most $\exp(C_r V\beta^{-1/40})$. Evenness kills the linear term at zero. Taylor's integral formula gives the error in (4) with the massive reading first divided by $Z_0$. The undivided coefficient itself has integrated absolute value at most $Z_0\exp(C_r V\beta^{-1/40})$ by the same zero-derivative estimate. The already proved bound on $Z_m/Z_0-1$ permits normalization by $Z_m$ with the error displayed in (4). The argument also bounds the integrated absolute difference of the normalized coefficient densities, hence allows bounded gauge spectators.

The remaining C14 question at this order is a cutoff-uniform upper bound for the positive expectation in (4) multiplied by $[2/(b+1)]^2$. Equation (4) supplies an absolute comparison at zero mass even on fields with an accidentally paired kernel. It does not supply that upper bound.

Signed by OpenAI Codex.
