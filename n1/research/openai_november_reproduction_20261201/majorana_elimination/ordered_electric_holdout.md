# First electric Ward residual after fitting the full gluino–glue current

Wilson–Majorana B08/E07, [issue 107][issue], input [00469fbf][input]. The [November massive-QCD target][qcd] and the [chiral SU(5) common-history target][chiral] motivate testing another physical insertion with the coefficients already fitted. Use the [electric test of PR 298][choice] in the signed compact SU(2) law with periodic spatial and antiperiodic temporal spin. Take the separation to be one third of the period $N$, with $3\mid N$.

For the full gluino–glue spectator $\chi$, let $c_i,\tau_i,s_i$ be the two original traces of the mass insertion, mixing-current difference and supercurrent difference. Fit the current coefficient $A$ and Ward mass $\mathfrak m$ by $s_i+A\tau_i+\mathfrak m c_i=0$ for both traces. Keep this fit for the temporal-gamma trace with the electric spectator $\chi^E$, denoted by subscript $3$.

At bare mass $m=\zeta/N^4$ and bare coupling $g$, the first surviving coefficient is
$$
\lim_{N\to\infty}\lim_{g\downarrow0}
\frac{N^8}{g^2}\big(s_3+A\tau_3+\mathfrak m c_3\big)
=3\beta_\chi ,
\qquad 2306.84407<3\beta_\chi<2306.84409 .
$$
The convergence is uniform for $\zeta$ on each compact real interval. The magnetic spectator $\chi^B$ gives the opposite residual at every cutoff where the full fit exists, by linearity in $\chi=\chi^E+\chi^B$.

**Calculation.** Use the two original thermal images and the harmonic spatial mode in [the compact Wilson formula (4)][compact]. For the magnetic spectator the ordered second mixing trace vanishes at every period. In the free Wilson inverse only the scalar and vector Clifford components occur. Its vector gives a trace of five gamma matrices. For its scalar the trace is proportional to $\operatorname{tr}(\gamma_0\gamma_j\gamma_k\gamma_l)=0$ with $j,k,l$ spatial frame labels. The centered time difference preserves this zero.

In the following limits let the coupling decrease to zero first at each period. The full two-row fit has $N^4\mathfrak m\to\zeta+\beta_\chi$ by [equation (8)][compact]. In the same order of limits $A\to0$ follows from the first fitted equation: $N^5s_1/g^2\to0$, $N^4c_1/g^2$ stays bounded, and $N^5\tau_1/g^2$ has a strictly negative limit by (7) at scaled mass zero. The electric $N^8\tau_3/g^2$ stays bounded by the spin-scalar image estimate in §3. Its product with $A$ tends to zero.

For $x$ in the nonzero spatial momentum lattice $2\pi\mathbb Z^3$, use $W_\rho(x)$ and $L_x$ from [equation (2)][compact] at $\rho=1/3$. Every sum below ranges over that lattice. Equations (5)–(6) and the differentiated scalar image in §3 give
$$
\begin{aligned}
\lim_{N\to\infty}\lim_{g\downarrow0} N^4 c_3/g^2
 &=12+24\sum_{\substack{x\in2\pi\mathbb Z^3\setminus\{0\}\\\mathrm{spatial\ momenta}}}W_\rho(x),\\
\lim_{N\to\infty}\lim_{g\downarrow0} N^8 s_3/g^2
 &=-12\zeta-24\sum_{\substack{x\in2\pi\mathbb Z^3\setminus\{0\}\\\mathrm{spatial\ momenta}}}(\zeta+L_x)W_\rho(x).
\end{aligned}
$$
The harmonic electric part supplies the two terms with coefficient $12$. Substitution cancels every term in $\zeta$. By (2), the sum of $24 L_x W_\rho(x)$ equals $\beta_\chi$ times the sum of $24W_\rho(x)$ plus $9\beta_\chi$. The remainder is $(12-9)\beta_\chi$. All component limits used here have the uniform majorants of §§2–3. In particular the same coefficient survives on the ordered full-spectator Ward root where $N^4m\to-\beta_\chi$.

**Enclosure at the physical clock.** The [replay][check] sums the signed-permutation orbits with maximum absolute integer momentum label at most 16, using outward interval operations. The shell of maximum label $k\ge17$ has $24k^2+2$ points. Writing $q=|x|$, use $6k<q<11k$, $0<W_{1/3}(x)<2q e^{-2q/3}$ and $L_x\le q^4/4$. Since $e^4>50$, the shell sums of $W_{1/3}$ and $L_xW_{1/3}$ are bounded by $572k^3/50^k$ and $572\cdot11^4 k^7/(4\cdot50^k)$. Successive majorants decrease by a factor smaller than $1/25$. Summing the two positive tails encloses the coefficient.

As a finite check the replay evaluates the original periodic gauge and antiperiodic fermion Fourier sums at real momenta and fits the two full traces. At $\zeta=0$ its electric readings in the displayed scaling lie between $-6698$ and $-6697$ at $N=12$, between $1891$ and $1892$ at $N=24$, and between $2246$ and $2247$ at $N=36$ in floating-point arithmetic. Independent internal OpenAI Codex reviewer `scope_review` checked the Clifford contraction, the limiting coefficient and these readings with a different Clifford representation. Human operator Li Botao. Run `python3 -IB check_ordered_electric_holdout.py` with NumPy, SymPy and mpmath installed. The interacting residual at stiffness $4\log N$ remains open.

## Fixed positive physical mass in the ordered compact law

At fixed physical mass $z$ choose the original bare mass $m=e^{z/N}-1$. For each compact interval of real $z$, there is a constant $C$ such that at every sufficiently large admitted period
$$
\lim_{g\downarrow0}\left(
|N\mathfrak m-z|+|A|+
\frac{N^5}{g^2}|s_3+A\tau_3+\mathfrak m c_3|
\right)\le \frac{C}{N^2}.
$$
This also includes $z=0$. At bare mass $m=z/N$ the same estimate holds with the mass error replaced by $|N\mathfrak m-z+z^2/(2N)|$. Both use the action, current normalization and separation of the fit above.

Write $h=1/N$ for the lattice spacing in the fixed unit box. In the [original propagator][compact], $w_s$ is the sum of $1-\cos k_j$ over the three spatial axes, $k_j=h x_j$, and $b=e^{hz}+w_s$. The inverse decay length $\omega_f$ obeys $2b\cosh\omega_f=b^2+1+\sum_{\substack{j\in\{1,2,3\}\\\mathrm{spatial\ axes}}}\sin^2 k_j$. The exact cancellation is
$$
2b\,[\cosh(hz)+w_s-\cosh\omega_f]
=2w_s[\cosh(hz)-1]+w_s^2
 +\sum_{\substack{j\in\{1,2,3\}\\\mathrm{spatial\ axes}}}(1-\cos k_j)^2 .
$$
It follows by substituting $\sin^2 k_j=2(1-\cos k_j)-(1-\cos k_j)^2$. This removes the entire term of order $h^3$ from the dispersion relation at fixed momentum.

Here are uniform remainder bounds for passing to the momentum sum. Write $q=|x|$, $E=(q^2+z^2)^{1/2}$ as in (5). For $0<q\le h^{-1/3}$, Taylor bounds for sine, cosine and hyperbolic cosine give
$$
|\cosh\omega_f-\cosh(hE)|\le C h^4(1+q)^4,\qquad
|b-\cosh\omega_f-\sinh(hz)|\le C h^4(1+q)^4 .
$$
The second bound follows directly from the exact cancellation. The first uses $|2w_s-h^2q^2|\le C h^4 q^4$ and bounded $z$. Since $q\ge2\pi$ and both $\omega_f$ and $hE$ exceed $c hq$ for some $c>0$, the mean-value theorem gives $|\omega_f/h-E|\le C h^2(1+q)^3$. The bosonic pole has $\cosh\omega_b=1+w_s$ and obeys the same bound with $q$ in place of $E$.

The temporal vector residue in (4) carries $1/(2b)$. Its difference from $e^{-hz}/2$ is bounded by $C h^2 q^2$. The spatial vector and scalar residues are $\sin(hx_j)/(2b\sinh\omega_f)$ times the original factor $i$, and $(b-\cosh\omega_f)/(2b\sinh\omega_f)$. Comparing them with $e^{-hz}x_j/(2E)$ (with the same $i$) and $e^{-hz}z/(2E)$ costs at most $C h^2(1+q)^4$. Indeed $|h^{-1}\sinh\omega_f-E|\le C h^2(1+q)^3$, $|h^{-1}\sin(hx_j)-x_j|\le C h^2 q^3$ and $|h^{-1}\sinh(hz)-z|\le C h^2$. The two thermal exponentials and their first three derivatives in $u=t/N$ retain an exponential factor $e^{-cq}$ on $1/4\le u\le5/12$. This follows by differentiating the two images with respect to the pole energy between their two values. The thermal denominator is $1+e^{-\omega_f/h}$. At $x=0$ the two signed powers of $1+m=e^{hz}$ give exactly $e^{-hz}$ times the continuum spin kernel, including at $z=0$.

For the gauge pole, the sine hats divided by $h$ equal their limiting momentum components up to $C h^2(1+q)^3$ at both $k_0=\pm i\omega_b$ and real spatial momenta. Every midpoint cosine differs from one by at most $C h^2(1+q)^2$. The two curl factors in (4), the denominator $h^{-1}\sinh\omega_b$ and both periodic images therefore give the same second-order bound times a polynomial in $1+q$ and $e^{-cq}$ for the scaled curvature and its first three $u$ derivatives. The periodic denominator stays bounded away from zero since $q\ge2\pi$. The zero spatial curvature term is the exact harmonic matrix in §1. For $q>h^{-1/3}$ the summable bounds of §2 for the original and continuum rows absorb $h^2$ using $1<h^2q^6$, including continuum modes outside the lattice grid. Summation gives an error bounded by $C h^2$ for every scaled row relative to $e^{-hz}$ times its continuum value. The centered difference costs at most $Ch^2$ additionally by Taylor's theorem and the third derivative bound.

In the continuum columns (5)–(6), the divergence equals $-z$ times the mass insertion for each spectator. The full two-trace matrix in scaled units has determinant bounded below on the compact $z$ interval by (7), and its entries are bounded there. Its finite ordered inverse is therefore uniformly bounded for large $N$. Solving the two equations gives the stated mass and mixing errors. Substitution in the independent electric row gives the residual estimate. Replacing $z$ by $N\log(1+z/N)$ proves the assertion for the linear bare-mass choice.

The [replay][check] evaluates the pole cancellation and the real-momentum finite sums. The independent internal reviewer checked the residue factor $e^{-hz}$ including the harmonic mode, the uniform high-momentum estimate and the positive-mass finite data. This result supplies an ordered massive comparison for the [November strategy][choice]. A bound on the same observables along the simultaneous interacting trajectory is still required.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/00469fbff6b758e5ef958b5d2b1e20bf35d62108
[choice]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/da0ead08234b8f578e3e30633c6e1494155cb23e/docs/november-research-choice.md
[compact]: ../../wilson_compact_ward_root/README.md
[check]: check_ordered_electric_holdout.py

[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Statement.lean#L31-L59
[chiral]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/SU5ExactJointTarget.lean#L88-L110
