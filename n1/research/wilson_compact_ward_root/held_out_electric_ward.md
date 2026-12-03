# Testing the full-supercurrent mass fit with an electric gluino–glue spectator

Wilson–Majorana B08 and E07, 2 December 2026. On the original spatially periodic and temporally antiperiodic Wilson–Majorana torus take $t=N/3$, with $3\mid N$. The bare coupling is $g$ and the dimensionless bare mass is $m$. The original two traces, labeled $i=1,2$, give the gluino–glue, mixing-current and supercurrent readings $c_i^O,\tau_i^O,s_i^O$. The label $O=E,B,\chi$ specifies the electric, magnetic or full gluino–glue spectator. Each full reading is the sum of its two component readings. All expectations use the original signed denominator and both thermal arcs. [Compact source, eqs. (1)–(9)](README.md) · [Mass and current mixing, §2](../team_20261124/b08/README.md) · [November mass-calibration comparison](../../../docs/november-research-choice.md)

## 1. The first nonvanishing spectator errors

The full fit solves $s_i^\chi+A\tau_i^\chi+\mathfrak m c_i^\chi=0$ for the mixing $A$ and Ward mass $\mathfrak m$. Apply the same coefficients to the second electric and magnetic traces. At $m=\zeta/N^4$, uniformly on compact real $\zeta$ intervals,

$$
\lim_{N\to\infty}\lim_{g\downarrow0}\frac{N^8}{g^2}
\begin{pmatrix}
s_2^E+A\tau_2^E+\mathfrak m c_2^E\\
s_2^B+A\tau_2^B+\mathfrak m c_2^B
\end{pmatrix}
=3\beta_\chi\begin{pmatrix}1\\-1\end{pmatrix},\qquad \beta_\chi>0.
\tag{1}
$$

Here $\beta_\chi$ is the full-probe mass shift in source eq. (2). Write $W_\rho(x)$ and $L_x$ for the thermal weight and scalar Wilson correction of that equation, at $\rho=t/N=1/3$ and nonzero spatial momenta $x\in2\pi\mathbb Z^3$. In the ordered limit, source eqs. (5), (6) and their scalar pole expansion give

$$
\begin{aligned}
\frac{N^4}{g^2}(c_2^E,c_2^B)&\longrightarrow (12,6)+
24\left(\sum_{\substack{x\ne0\\\mathrm{spatial\ momenta}}} W_\rho(x)\right)(1,1),\\
\frac{N^8}{g^2}(s_2^E,s_2^B)+\zeta\,\frac{N^4}{g^2}(c_2^E,c_2^B)
&\longrightarrow -24\left(\sum_{\substack{x\ne0\\\mathrm{spatial\ momenta}}}
L_xW_\rho(x)\right)(1,1).
\end{aligned}
$$

The full zero-spatial-momentum term supplies $(12,6)$ and the corresponding $(-12\zeta,-6\zeta)$ in the rescaled currents. Source eq. (8) gives $N^4\mathfrak m\to\zeta+\beta_\chi$. The full first trace gives $A\to0$ because $N^5s_1^\chi/g^2\to0$, $N^7 c_1^\chi/g^2$ stays bounded and $N^5\tau_1^\chi/g^2$ has strictly negative limit. Also $N^8\tau_2^{E,B}/g^2$ stays bounded by the same scalar expansion. The mean of the two limiting $c_2$ readings is $9+24\sum_{\rm spatial\ momenta}W_\rho$. Multiplying that mean by $\beta_\chi$ gives $24\sum_{\rm spatial\ momenta} L_xW_\rho$. The deviations from the mean are $+3$ and $-3$. This proves (1) with the compact-uniform majorants of source §§2–3.

**Finite-regulator optimality.** Keep the first full trace satisfied, with $\tau_1^\chi\ne0$, and vary the trial Ward mass. After eliminating the mixing, the second reading for spectator $O$ is affine in the trial mass with slope $c_2^O-\tau_2^O c_1^\chi/\tau_1^\chi$. If the two slopes have the same strict sign, the full fit uniquely minimizes the larger absolute component error under this constraint. The errors sum to zero at the fit. Moving the mass in one direction increases the larger signed extreme, while moving it in the other direction decreases the smaller one. This also covers zero error at the fit. The scaled slopes $N^4/g^2$ times their original values have the two strictly positive limits displayed above. The hypothesis thus holds for sufficiently small $g>0$ at each sufficiently large $N$ in this regime.

## 2. The mass correction at positive reference mass

Take $m=z/N$ with $z$ in a compact subinterval of $(0,\infty)$. There is a constant uniform on that interval such that

$$
\left|\lim_{g\downarrow0}N\mathfrak m-N\log(1+z/N)\right|
+\left|\lim_{g\downarrow0}A\right|
+\left|\lim_{g\downarrow0}\frac{N^5}{g^2}
       (s_2^E+A\tau_2^E+\mathfrak m c_2^E)\right|\le\frac{C}{N^2}.
\tag{2}
$$

Thus $N(\lim_{g\downarrow0}N\mathfrak m-z)\to-z^2/2$ in the original normalization.

**Proof.** Write $\varepsilon=1/N$, $q=|x|$, $E=(q^2+z^2)^{1/2}$. In the source's nonzero-momentum fermion pole set $w_j=1-\cos(\varepsilon x_j)$ with $j$ enumerating the three spatial axes, $w$ their sum, $b=1+z\varepsilon+w$, and $S^2$ the spatial sum of $\sin^2(\varepsilon x_j)$. At fixed momentum,

$$
\begin{aligned}
2(\cosh\omega_f-1)&=((b-1)^2+S^2)/b
=\varepsilon^2 E^2-\varepsilon^3 z^3+O(\varepsilon^4),\\
(b-\cosh\omega_f)/\varepsilon&=z-\varepsilon z^2/2+O(\varepsilon^2),\\
\omega_f/\varepsilon&=\sqrt{q^2+[N\log(1+z/N)]^2}+O(\varepsilon^2).
\end{aligned}
$$

The temporal gamma residue contains $1/b$. Its spatial and scalar counterparts contain this same factor times $\sin(\varepsilon x_j)/\sinh\omega_f$ and $(b-\cosh\omega_f)/\sinh\omega_f$, respectively. Both thermal images therefore equal the continuum images at mass argument $N\log(1+z/N)$ times $1-z/N$ through first order. At $x=0$ the exact prefactor is $(1+z/N)^{-1}$ and the exact mass argument is $N\log(1+z/N)$. The rescaled periodic gauge pole, midpoint clover factors, and product of the two curl rows divided by $\varepsilon^2$ are even in $\varepsilon$, taking the positive boson pole at $\varepsilon>0$ with its odd extension. The centered time difference divided by $\varepsilon$ also has zero linear correction.

For summability, vary $\varepsilon$ from zero to $1/N$ at each included centered grid point. Using $2w_j=w_j^2+\sin^2(\varepsilon x_j)$ and $|\varepsilon x_j|\le\pi$ gives

$$
(z+w/\varepsilon)^2+
\sum_{\substack{j=1,2,3\\\mathrm{spatial\ axes}}}
\sin^2(\varepsilon x_j)/\varepsilon^2
\ \ge\ z^2+2w/\varepsilon^2
\ \ge\ z^2+4q^2/\pi^2 .
$$

The first two derivatives in $\varepsilon$ of $b$, $1/b$, $\sin(\varepsilon x_j)/\varepsilon$, and $w_j/\varepsilon^2$ have polynomial bounds in $1+q$ by the integral Taylor formula. Factor $\varepsilon$ out of the square root in $2\operatorname{arsinh}(\sqrt{((b-1)^2+S^2)/b}/2)/\varepsilon$. The displayed lower bound controls its differentiated denominators. For the boson use $q\ge2\pi$ on nonzero modes. Both divided poles are bounded below by a positive multiple of $q$ there, since their undivided arguments are bounded. Hence both thermal images and the periodic gauge images, with up to two $\varepsilon$ derivatives and three clock derivatives near $\rho=1/3$, have a bound polynomial in $1+q$ times $e^{-c q}$ for some $c>0$. The Taylor remainders sum to $O(N^{-2})$. The omitted continuum tail beyond the centered grid is exponentially small.

Apply the continuum relation $s_i=-z c_i$ from source eqs. (5)–(6) at the shifted argument. The common residue cancels in the fit. The scaled full determinant has a compact-uniform positive lower bound by source eq. (7). Perturbing this two-by-two solve by the summed second-order remainder gives (2), including the unused electric trace.

## 3. An actual signed response between the two coupling regimes

Return to $m=\zeta/N^4$. Take the three-row determinant $\det(c,\tau,s)$ in the order full first trace, full second trace, electric second trace. Adding $A\tau+\mathfrak m c$ to its last column gives $\det(c,\tau,s)=\delta(s_2^E+A\tau_2^E+\mathfrak m c_2^E)$ when the full minor $\delta=c_1^\chi\tau_2^\chi-c_2^\chi\tau_1^\chi$ is nonzero. The determinant remains defined whenever the signed partition function is positive. By (1) and the full minor,

$$
\lim_{N\to\infty}\lim_{g\downarrow0}
\frac{N^{17}}{g^6}\det(c,\tau,s)
=-3456
\left(\sum_{\substack{x\ne0\\\mathrm{spatial\ momenta}}}L_xW_\rho(x)\right)
\left(\sum_{\substack{x\ne0\\\mathrm{spatial\ momenta}}}\partial_\rho W_\rho(x)\right)>0 .
\tag{3}
$$

Indeed the scaled $\tau_1^\chi$ tends to $24\sum_{\rm spatial\ momenta}\partial_\rho W_\rho<0$ and the scaled $c_1^\chi$ has vanishing leading term. At $\rho=1/3$, retaining only the six shortest momenta in each positive sum bounds (3) below by

$$
15552(2\pi)^7\frac{e^{-8\pi/3}-e^{-16\pi/3}}{(1-e^{-4\pi})^2}>0 .
$$

At $g^2=480\cdot146279772979200\,\log N/N$ the original determinant times $N^{17}/g^6$ tends to zero. Source eq. (9) gives $u=g^2/146279772979200$, $b=m+u\ge u/2$, $d_t\ge N/4$ and $\log(1+b/4)\ge b/5$ for sufficiently large $N$. The exponential is at most $N^{-12}$ and the prefactor is bounded by $C N/\log N$ since $\eta N^{3/2}\to0$. Apply this bound to all nine entries. At $g^2=K/\log N$ for fixed $K>0$ the exponential is bounded by $\exp(-c_K N/\log N)$, which gives decay faster than any inverse power of $N$ for the determinant. Both conclusions use the signed integrated cofactors.

Consequently at some $0<g^2<480\cdot146279772979200\,\log N/N$ the negative derivative of $N^{17}\det(c,\tau,s)/g^6$ with respect to $g^2$ is at least the difference of its endpoint values divided by this interval length. That difference tends to (3). Use the mean-value theorem after extending the quantity continuously at zero by its fixed-period limit. The derivative is an actual insertion on the original measure at fixed bare mass. Replace each column in turn by its connected insertion of the Wilson action $S_W$ (the joint expectation minus the product of the two expectations), sum the three determinants, subtract $3g^2\det(c,\tau,s)$, and multiply by $N^{17}/(g^2)^5$. Differentiating $\exp(-S_W/g^2)$ gives the positive covariance sign.

For each fixed $\zeta$ and all sufficiently large $N$, both $\delta$ and $\det(c,\tau,s)$ are nonzero functions of $g^2$ by their ordered limits. At fixed $N$ their unnormalized numerators are entire in $1/g^2$ because the Wilson action is bounded and the Grassmann integral is a finite polynomial. The signed partition function is positive on the mass cap. Each determinant has only isolated zeros on the positive coupling axis. Taking their countable union over the periods shows that outside a countable set of constants $K>0$, the full fit on $g^2=K/\log N$ exists and the electric residual is nonzero at every sufficiently large finite cutoff. The exceptional set may depend on $\zeta$. Both determinants can shrink faster than every inverse power of $N$. The sign at $K=1$, a bound on their ratio in physical units at the interacting mass, and B08.3.3 remain open. [Existing necessary mass location for a surviving odd sector](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/30ef9cafee079b2ccc0cee05feab63dc65b0faeb/n1/research/openai_november_reproduction_20261201/continuum/x3_b08_full_tube_odd_source_vanishing.md)

**Replay.** Run the adjacent [finite Fourier check](verify_held_out.py) with Python, NumPy and SymPy. It evaluates the time sums on real periodic and antiperiodic frequencies and retains the compact zero mode. The symbolic coefficients and the electric and magnetic errors at $N=24,36,48,72$ test the ordered calculation.
