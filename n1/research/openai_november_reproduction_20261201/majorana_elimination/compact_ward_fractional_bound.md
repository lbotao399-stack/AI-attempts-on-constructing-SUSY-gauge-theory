# Cutoff-uniform first fractional Ward coefficient

Wilson–Majorana B08, [Issue 107][issue], input [bfef6b2c][input]. Human operator Li Botao, OpenAI Codex. Use the original November [vacuum and marked calibration](compact_ward_log_coefficients.md). Write $h=1/N$, $m=\mu h^4$ for the bare mass, $g$ for the bare coupling, and $\lambda=4/g^2$. The [fixed-period fractional expansion][frac] defines $\zeta_N(m)$ as the coefficient of $g/\log(2N^4\lambda)$ in the measured Ward mass after its entire rational logarithmic part is retained. For every fixed $M$ there is a finite $C_M$ such that
$$
 \sup_{|\mu|\le M}N^4|\zeta_N(\mu/N^4)|\le C_M
 \qquad(3\mid N,\ N\text{ sufficiently large}).
 \tag{1}
$$

## Shifted sampling of the vacuum Hessian

The source's two lattice symbols are $\widehat q^{\,2}=4\sum_{\nu\,\mathrm{axes}}\sin^2(q_\nu/2)$ and $\Delta_m(q)=(m+\sum_{\nu\,\mathrm{axes}}(1-\cos q_\nu))^2+\sum_{\nu\,\mathrm{axes}}\sin^2q_\nu$. In a ball about zero the latter is bounded below by $c(|q|^2+m^2)$ uniformly in the stated mass cap. Indeed $(m+W)^2\ge m^2/2-W^2$, where the Wilson term $W$ is $O(|q|^2)$, and the sine square sum is bounded below by a positive multiple of $|q|^2$. Both symbols have a common strictly positive lower bound off that ball for all sufficiently small $|m|$. Each mixed derivative of order $j\ge1$ of either logarithm is bounded by $C_j|q|^{-j}$ off zero. This follows by differentiating the quotient, since derivatives of the symbols of orders one and at least two cost $C(|m|+|q|)$ and $C_j$, respectively.

Use the full four-dimensional periodic momentum grid shifted by $h\theta$, omitting the zero integer gauge mode, or the thermal grid shifted by $h\theta$, including every fermion mode. Take $|\theta|\le1$. For $j=2,3$, any order-$j$ logarithmic derivative has zero integral over the torus. At a zero of the symbol, excising the ball of radius $\epsilon$ leaves a boundary term $O(\epsilon^{4-j})$. Its normalized discrete sum differs from the integral by at most $C_j h^{4-j}$, as follows.

On a smooth dyadic shell of radius $r\ge h$, the $L^1$ norm of the sixth derivatives of the localized integrand is at most $C r^{4-j-6}$. Choose cutoffs by rescaling a single smooth bump and keep a smooth periodic piece outside a fixed small ball. The normalized sampling formula on the torus picks Fourier frequencies $Nl$, $l\in\mathbb Z^4$, with a phase of modulus one for any shift. Six integrations by parts in a largest component of $l$ bound the discrepancy on the shell by
$$
 C h^6r^{4-j-6}\sum_{l\ne0\,\mathrm{Fourier\ modes}} |l|^{-6}.
$$
The geometric shell sum costs $C h^{4-j}$. Take the core cutoff equal to one for $|q|\le2h$, with support in $|q|\le4h$. Its continuum integral costs the same. All retained core samples are at distance at least $(\pi-1)h$ for the fermion and $(2\pi-1)h$ for the gauge sum; the omitted gauge sample is entirely in the core. There are a bounded number of core samples. This proves the claim. Since there are $N^4$ grid sites and each physical-angle derivative supplies $h$, the *unnormalized* sums of the physical-angle second and third derivatives are uniformly bounded.

For flat Cartan holonomy $\theta$, removing the charged constant gauge momentum from the [flat measure][flat] gives the prefactor in the source's original quaternion volume $dp$:
$$
 \frac{J_0(p(\theta))p_m(p(\theta),0)}{J_0(0)p_m(0)}
 =\left[\prod_{\nu\,\mathrm{axes}}\sec\frac{\theta_\nu}{2N}\right]
   (N^2\widehat p_{0,\theta}^{\,2})^2\,
   W_N(\theta)\frac{P_N(\theta,m)}{P_N(0,m)} .
 \tag{2}
$$
At zero twist take the continuous value after cancelling the gauge zero-mode pole. Here $p_{0,\theta}=\theta/N$, $J_0$ includes the Haar and nonconstant Gaussian factors, and $p_m$ is the signed vacuum polynomial. The charged orbit and transverse Hessian factors give exponent $-2$ on each nonzero gauge momentum. The two charged fermion factors each give exponent $+1$ on the thermal grid. The four constant link blocks have normalized Haar density $(1-|p_\nu|^2)^{-1/2}$ in the quaternion vectors, with $|p_\nu|=|\sin(\theta_\nu/(2N))|$. Equivalently, the constant-block log-link Jacobian in [the source computation][gauge] is multiplied by the Jacobian from quaternion to log-link coordinates. Equation (2) evaluates the prefactor at the indicated point, keeping its original integration volume.

At zero, its logarithm has vanishing gradient by the color and coordinate symmetries. Its second derivatives in the physical angles have a uniform limit. To see this, the near-center third-derivative bound controls the error of a centered second difference with step $\rho$ by $C\rho$. At fixed sufficiently small $\rho$ the critical-density limit in [the Wilson pole calculation][critical] gives (2) at both sample points, uniformly in $\mu$. Take $\rho\downarrow0$. Off-diagonal entries vanish by separate coordinate reflections. In temporal and spatial order the diagonal limits are
$$
 2(d_t-1/3),\qquad 2(d_s+1/3),\quad 2(d_s+1/3),\quad 2(d_s+1/3).
$$
Here $d_t,d_s$ are the [nonzero winding coefficients][center]. The central factor $|\theta|^4 H^2/16$ supplies $(|\theta_s|^2-\theta_0^2)/3$ at degree two.

## Exact trace and fractional vacuum term

In the mean of the four diagonal entries the homogeneous singularity of each lattice logarithmic Hessian is $\tfrac14\Delta_q\log|q|^2=|q|^{-2}$. For the per-symbol physical-angle sums at $\theta=0$, replacing the trace by this homogeneous term with a fixed smooth cutoff equal to one near zero changes the **sum minus integral** by $O_M(h^2)$ in physical-angle units. On $r\ge c h$ the residual and its order-$k$ derivatives are bounded by $C_{M,k}r^{-k}$. In fact the symbol divided by $|q|^2$ has logarithm with order-$k$ derivatives bounded by $C_{M,k} r^{2-k}$ there: the Taylor corrections are $O(r^4+|m|r^2+m^2)$ before division, and $|m|\le Mh^4$. The same estimates hold on the core outside $|q|\le\sqrt{|m|}$ with bounded trace residual. Inside this last ball the integral of its $C|q|^{-2}$ bound costs $O(|m|)$. All retained core samples are at distances of order $h$ or greater. Applying the preceding six-derivative shell bound to the residual gives $O_M(h^4)$ in the normalized sum, hence $O_M(h^2)$ after multiplying by $N^2$. The trace integral of the whole Hessian is zero.

For the homogeneous kernel, rescale the momenta to $2\pi(n+a)$, with $a=0$ (omit $n=0$) or $a=(1/2,0,0,0)$ (thermal time). The limiting sample sum minus its continuum integral is $Z_a(1)/(4\pi^2)$, where $Z_a(s)$ continues $\sum_{n+a\ne0\,\mathrm{momenta}}|n+a|^{-2s}$ from $\Re s>2$. Indeed beyond radius $R$ the discrepancy of smooth shells of the homogeneous kernel costs $C R^{-4}$ by the same six integrations. This gives cutoff independence, an $O(N^{-4})$ error for the fixed smooth cutoff after rescaling, and permits a Gaussian cutoff for evaluating the limit. For that cutoff integrate the shifted heat sum minus $\pi^2/u^2$ from $u=t$ to infinity and send $t\downarrow0$. Poisson summation of the Gaussian gives an integrable remainder at zero after removing $\pi^2/u^2$, including the omitted constant at $a=0$. Splitting the Mellin integral at one gives precisely $Z_a(1)$: the meromorphic integral of the subtracted leading term is $\pi^2/(s-2)$, equal at one to the subtracted continuum tail.

Jacobi's four-square theorem counts the signed ordered integer representations of $k$ by $8\sum_{d\mid k,\,4\nmid d\,\mathrm{divisors}}d$. Thus, writing $\zeta$ for the Riemann zeta function,
$$
 Z_0(s)=8(1-4^{1-s})\zeta(s)\zeta(s-1),
 \qquad Z_0(1)=-8\log2.
$$
For the thermal sum use $2(n+a)$, with precisely its first coordinate odd. A squared norm congruent to $1$ modulo four has exactly one odd coordinate; by permutation symmetry its assigned coordinate retains a quarter of the representations. On odd $k$, the character $\chi_4(k)=1,-1$ for $k=1,3\bmod4$ projects onto $k=1\bmod4$ by $(1+\chi_4(k))/2$. With $L(s,\chi_4)$ its Dirichlet $L$ function, the divisor convolution yields
$$
 Z_a(s)=4^s\left[(1-2^{-s})(1-2^{1-s})\zeta(s)\zeta(s-1)
                      +L(s,\chi_4)L(s-1,\chi_4)\right],
 \qquad Z_a(1)=\pi/2-\log2 .
$$
Here $L(1,\chi_4)=\arctan 1=\pi/4$, $L(0,\chi_4)=1/2$ from the Abel limit of $1/(1+x^2)$ at one, $\zeta(0)=-1/2$, and $\zeta$ has residue one at one. These evaluations use analytic continuation of the absolutely convergent divisor identities. The trace mean of the logarithm in (2) is therefore
$$
 \frac{\pi/2+7\log2}{2\pi^2}+O_M(N^{-2}).
 \tag{3}
$$
The chart term adds $1/(4N^2)$ per diagonal. As a separate normalization check the left-hand limit equals $(d_t+3d_s+2/3)/2$ from the winding sums.

The sphere in the [central radial calculation][angular] has twelve quaternion coordinates. Averaging the degree-two *relative* vacuum prefactor on that sphere gives $(2N)^2r^2/8$ times the sum of its four physical-angle logarithmic Hessian entries, by the three colors, the Taylor factor $1/2$, and the sphere factor $1/12$. Its radial integral has fractional coefficient $-3\sqrt\pi\,\mathfrak l/4$ in units of $(2N^4\lambda)^{-7/2}$, whereas the leading logarithmic radial coefficient is $\mathfrak l/4$ in units of $(2N^4\lambda)^{-3}$. Thus in the original vacuum, divided by its leading logarithm coefficient $A_N$ and with its common Laplace power extracted, the coefficient of $g$ is
$$
 -\frac{3}{\pi^2}\sqrt{\frac\pi8}\,(\pi/2+7\log2)+O_M(N^{-2}).
 \tag{4}
$$
The limiting coefficient lies strictly between $-1.223425839658768412$ and $-1.223425839658768410$.

## Marked rows

The [source expansion][frac] isolates two contributions at fractional order: a degree-two ordinary marked Gaussian response, and a degree-six harmonic insertion carrying the explicit $\lambda$ factor. Its mixed terms vanish at the required degree by translation and the color contractions. On the critical window the ordinary response and its first two physical-angle derivatives along the twelve axes are $O_M(h^3)$ for scalar spin components and $O_M(1)$ for vector components, before the vacuum prefactor. The harmonic bounds in that source have the same orders after extracting the physical-angle factors, including the scalar contact cancellation at $m=0$. In the older estimate the logarithmic loss entered from the degree-two vacuum prefactor multiplying the degree-zero insertion. Equation (2) and the uniform Hessian bound remove that loss for both insertions. The conversion to quaternion derivatives costs $(2N)^2$ while $(2N^4\lambda)^{-1/2}=g/(\sqrt8 N^2)$. The canonical coefficients of the $g$ term in the undivided affine rows are therefore $O_M(h^3)$ or $O_M(1)$, respectively, in units of $A_N$.

In the determinant ratio $-h\det(S,T)/\det(C,T)$, each numerator term contains one scalar component and the ordered denominator has its positive uniform margin. Differentiating the quotient gives (1). More generally, retain all affine logarithmic rows from [the vacuum calculation](compact_ward_log_coefficients.md) and insert the fractional rows once. On the common disc about $1/\log\lambda=0$, the canonical scalar entries of the affine rows divided by $\log\lambda$ are still $O_M(h^3)$ and their vector entries are bounded. Thus the entire first fractional contribution, including its rational logarithmic denominator, has magnitude at most $C_M N^{-4}g/\log\lambda$ for positive sufficiently small $1/\log\lambda$. This controls the first omitted coupling power on the critical comparator. The higher-power remainders of the original finite-period saddle analysis still depend on $N$.

The [checker](check_compact_fractional_vacuum.py) evaluates the four-axis trace using independent winding intervals, checks (4) with outward arithmetic, and samples the original finite-grid Hessians at $N=12,24,48$, $\mu=-769,0,769$. Run `python3 -IB check_compact_fractional_vacuum.py`. Distinct internal OpenAI Codex reviewers `scope_review` and `transfer_review` checked the mesh bound, the toron normalization and the marked projection. `scope_review` independently replayed the checker and checked the complete order-$g$ bound.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/bfef6b2c713afca8e3b04cc4b297138059617294
[frac]: ../../stage45_ordered_physical_ward_20261128/compact_toron_ward_first_fractional.md
[angular]: ../../stage45_ordered_physical_ward_20261128/compact_toron_fractional_term.md
[gauge]: ../../stage45_ordered_physical_ward_20261128/ward_pure_gauge_polarization.md
[flat]: ../../stage45_ordered_physical_ward_20261128/flat_holonomy_finite_part.md
[critical]: critical_holonomy_response_limit.md
[center]: limiting_ward_integral.md
