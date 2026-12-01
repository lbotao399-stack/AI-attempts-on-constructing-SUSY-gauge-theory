# E08: a low-energy certificate from the true finite thermal transfer moments

The [finite source rank proof](./e08-stage30-saturated-finite-rank.md) proves two independent original fixed-spin source slabs, not their low-band independence. This note gives explicit sufficient tests expressed in actual Wilson–Majorana transfer moments, plus finite-volume estimates showing why the Hodge witness is a poor shortcut at either coupling extreme. No low-band certificate has been evaluated on the original transfer, and E08 remains open.

## Positive spectral measure and certificate

Use the same original physical $T,D_A,D_T,Z=\operatorname{Tr}T^{N_t}$, ordinary thermal seam, and separated source supports with $a,b\ge1$ remaining transfer steps. Write $S=T/\Lambda$ for a **certified** upper scale $\Lambda\ge t_*=\|T\|>0$. For each pair of scalar functions on $[0,1]$ use
$$
G[f,g]_{ij}=\frac{1}{Z}\operatorname{Tr}\left(D_i^*T^a f(S)D_j T^b g(S)\right),
\quad G_0=G[1,1].
$$
Its spectral expansion is the positive matrix-valued measure
$$
d\mu(s,t)=\frac1Z\sum_{m,n} t_m^a t_n^b\,w_{mn}^* w_{mn}\,
                 \delta_{t_m/\Lambda}(ds)\delta_{t_n/\Lambda}(dt),\quad
 w_{mn,i}=\langle m,D_i n\rangle .
$$
It is a positive Hilbert-space measure of the same **signed** original system, not a gauge Pfaffian positivity claim. For $x\in(0,1)$ let $G_{\rm low}(x)=\mu([x,1]^2)$. This enforces low energy at *both* endpoints. In particular any certified margin for this block also implies a margin for a physical band $t_m,t_n\ge x t_*$, since $\Lambda\ge t_*$. A tight $\Lambda$ matters; $\lambda_{\max}(P_JTP_J)+\|T-P_JTP_J\|$ is a valid upper estimator.

For $0\le p\le1$ increasing on $[0,1]$, outside the two-sided band $p(s)p(t)\le p(x)$, and inside it the multiplier is at most 1. Therefore,
$$
G_{\rm low}(x)\succeq G[p,p]-p(x)G_0 .
$$
This immediately gives the cheap monomial certificate $G[x\mapsto x^n,x\mapsto x^n]-x^nG_0\succ0$. The denominator common to both sides cancels when only strict rank is tested; use the same original $Z$ when attaching a quantitative margin. With certified matrix errors $e_p,e_0$ in operator norm, certify
$$
\lambda_{\min}\!\left(\widehat G[p,p]-p(x)\widehat G_0\right)>e_p+p(x)e_0 .
$$
Another invariant form is a generalized-eigenvalue comparison against $G_0$: choose $G_0$-orthonormal channel variables only after its error is outward-transformed. One must not substitute $Z$ at the increased temporal extent in polynomial moment summands. The actual raw moments are $\Lambda^{-r-s}\operatorname{Tr}(D_i^* T^{a+r}D_j T^{b+s})/Z$.

Power moments can miss full rank even if every supporting pair is above $x$: their **product** may be below $x$. A sharper complete family away from the threshold is
$$
p_{n,k}(s)=\sum_{j=k}^n {n\choose j}s^j(1-s)^{n-j}.
$$
These filters are increasing and bounded between zero and one. If the tested spectrum has rank-two $G_{\rm low}(y)$ for some $y>x$, choose $k/n\to c$ with $x<c<y$. Then $G[p,p]\succeq p(y)^2 G_{\rm low}(y)$, $p(y)\to1$, and $p(x)\to0$, so the certificate succeeds with exact moments for sufficiently large finite $n$. The binomial inequalities $p(x)\le e^{-n D(k/n\|x)}$ for $k/n>x$ and $1-p(y)\le e^{-n D((k-1)/n\|y)}$ when $y>(k-1)/n$ may be used, or the exact finite sums. This is a sufficient certificate for fixed data, not proof that the required low-spectrum weight exists. The [replay](./e08_low_filter.py) exhibits exact moment-level controls showing both failure of power and success of the two-axis filter, on illustrative spectra rather than Wilson measurements.

## A usable same-law trace truncation budget

For $K$ the normalized actual temporal gauge convolution (identity on finite Fock), let $P_J$ enforce all spatial link spins $j\le J$ and restrict throughout to Gauss states. Use the same cutoff in both physical source columns and vacuum; $P_J$ commutes with $K$. Write $T=K^{1/2}A K^{1/2}$ and $D_i=K^{1/2}A_i K^{1/2}$. $A=vM_0$ and $A_i=vM_i$ are bounded on the finite spatial slice; actual bounds may use finite coherent source coefficients, not an assumed Wilson gap. For all $B$ in $\{T,D_A,D_T\}$, with middle multipliers $A_B$,
$$
 \|B-P_JBP_J\|_1
 \le 2\|A_B\|\sqrt{\operatorname{Tr}K\,\operatorname{Tr}((I-P_J)K)}.
$$
This follows by factoring each of $(I-P_J)B$ and $P_JB(I-P_J)$ into two Hilbert–Schmidt factors. It supports the signed **raw** moment and $Z$ errors by ordinary trace ideal telescoping: replace one factor at a time in $\operatorname{Tr}(D_i^*T^{a+r}D_j T^{b+s})$, paying its trace-norm error times operator norms of all others. For $T^q$ this costs at most $q\Lambda^{q-1}\|T-T_J\|_1$; powers of $T_J$ on the projected Hilbert space take no phantom identity on its complement. Complex entrywise bounds give matrix operator error at most twice the worst entry error for a two-by-two matrix. Apply interval division only if a validated lower bound for $Z$ is positive. For strict rank one may simply omit the common $Z$ throughout the PSD test.

Use the exact actual link spectrum $k_{n/2}=I_{n+1}(\beta)/I_1(\beta)$ with multiplicity $(n+1)^2$. Set $L_+$ to spatial link count, $d_F=2^{6V_s}$, $U=\sum_{n\ge0}(n+1)^2k_{n/2}$ and $U_J=\sum_{n>2J}(n+1)^2k_{n/2}$. Before Gauss projection,
$$
\operatorname{Tr}K\le d_F U^{L_+},\qquad
\operatorname{Tr}((I-P_J)K)\le d_F L_+ U_J U^{L_+-1}.
$$
Gauss restriction can only improve the bounds. Each summand is at most $(n+1)^2(\beta/2)^n/(n+1)!$. The ratio of consecutive majorant terms is $(\beta/2)(n+2)/(n+1)^2$, decreasing for $n\ge0$. Start at $n_0>2J$ after this ratio is $<1$ and bound the remaining sum geometrically (finite earlier terms handled explicitly). This produces rigorous finite moment errors with the exact joint source matrix elements selected by [the harmonic band](./e08-stage30-dressed-harmonic-bandwidth.md). The raw $d_F U^{L_+}$ budget can be exceedingly pessimistic; it is not a claim of computational efficiency on side 3. A more practical filter uses symmetry-restricted trace/error estimates and evaluates $p(S)$ directly rather than cancelling large monomial coefficients.

## The actual complementary probes are not guaranteed low-energy

Let $w$ be the previous normalized one-hole trial, $u$ its two-hole Hodge copy, and $H$ the same physical curvature vector so that $K^{1/2}w=H/A$ with $A=\|K^{-1/2}H\|$. Use physical band $\mathcal P_x=1_{[x t_*,t_*]}(T)$ and the elementary exact inequality $\|\mathcal P_x w\|\le\|Tw\|/(x t_*)$. The following are **upper**, not lower, bounds and do not bound all source-operator low-energy overlaps.

* **Small $\beta$.** The full $H$ carries a plaquette's four half-integer link characters term by term, including when one link also enters the adjoint transport. Thus the $K$ eigenvalues in its wavefunction support are $O(\beta^4)$, uniformly for the finite set of selected link harmonics. Consequently $\|K^{1/2}w\|=O(\beta^2)$, and similarly for $u$. The constant-gauge top state has $\langle\Omega,T\Omega\rangle=\int v\ge e^{-2\sum_p\alpha_p}\to1$. Therefore, at fixed $x>0$, both $\|\mathcal P_x w\|$ and $\|\mathcal P_x u\|$ are $O(\beta^2)$, possibly zero. The exact finite rank witness cannot itself give a stable lower band overlap.
* **Large $\beta$ at fixed spatial volume and regulator.** In the actual Wilson transfer the spatial plaquette coefficients obey $0<c_-\le\alpha_p/\beta\le c_+<\infty$. In each curvature word $|b_p|\le\sqrt{2(1-\tau_p)}$, and adjoint transport is orthogonal, so $\|H(U)\|\le C_H\sqrt{X(U)}$ with $X=\sum_p(1-\tau_p)$. Uniform positivity and boundedness of $M_0$ at fixed volume follow from the compact range and $B\succeq(1+m)I$. Since $A\ge\|H\|>0$,
$$
 \|Tw\|\le C_H\|M_0\|_\infty (2 e c_-\beta)^{-1/2}/\|H\|,
$$
and the same argument holds for $u$. Here the upper uses $T w=K^{1/2}vM_0H/A$, without assuming $M_0$ preserves the Hodge subspaces.

**Why $t_*$ does not vanish in the latter fixed-volume estimate.** Use the equal nonzero norm $\|A^{1/2} K A^{1/2}\|$ for $A=vM_0$. Let $E_r$ be the spatial gauge-invariant event that every link lies within geodesic radius $r=\beta^{-1/2}$ of some pure-gauge configuration (product normalizations allowed), and let $\psi=1_{E_r}\Omega$. Test $A^{-1/2}\psi$ in the Rayleigh quotient. On $E_r$, each plaquette angle is at most $4r$; hence $v\ge e^{-8c_+ N_p}$ and $\|A^{-1/2}\psi\|^2\le C\mu(E_r)$ with a fixed finite-volume constant. The numerator is the actual $\langle\psi,K\psi\rangle$ because the top Fock state is gauge singlet and constant. If $U\in E_{r/2}$ and all normalized temporal link noises have angle at most $r/2$, the distorted field is in $E_r$. Each noise has probability bounded uniformly below at large $\beta$: integrate $e^{-\beta(1-\cos\theta)}\sin^2\theta$ over $[0,r/2]$ for the numerator, use $\sin\theta\ge2\theta/\pi$ and $1-\cos\theta\le\theta^2/2$ there, and use $1-\cos\theta\ge2\theta^2/\pi^2$ for a Gaussian denominator upper. The fixed number of link noises therefore gives $\langle\psi,K\psi\rangle\ge c\,\mu(E_{r/2})$.

For completeness, the Haar ratio $\mu(E_{r/2})/\mu(E_r)$ is bounded below uniformly as $r\to0$: tree gauge converts the remaining $L_+-V_s+1$ link variables to independent Haar variables, and the quotient image of $E_r$ contains the product of balls radius $r$ and lies in product balls radius $\ell r$, where $\ell$ is the largest rooted-tree cycle length. Distances accumulate by bi-invariance along the tree cycle. Haar ball volume is comparable to radius cubed at the identity. The lower and upper product balls thus give a strictly positive ratio at fixed volume. Taken together $t_*\ge c(V_s,m)>0$ for sufficiently large $\beta$. It follows that $\|\mathcal P_x w\|,\|\mathcal P_x u\|=O(\beta^{-1/2})$ at each fixed $x>0$, with constants allowed to deteriorate severely in volume. This says nothing uniform in the continuum cutoff and does not imply that the true source overlaps on other states vanish.

No strictly positive overlap of these Hodge probes with any prescribed low-energy band is inferred at either end. For a finite actual positive result evaluate the PSD filter margin on the same physical transfer/source kernels at definite $g,m,N_t,x$ and certify its matrix error. A continuum E08 estimate still needs a uniform margin and genuine mixed source/contact control on its physical cutoff trajectory.
