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

## A uniform finite-period lower bound after refitting both coefficients

Use the two original temporal-gamma traces with electric and magnetic spectators and the original scalar trace with the full spectator. For a trial mass and mixing coefficient, write their vacuum-normalized errors as $r_E,r_B,r_1$, respectively, in the original units of $s_i+A\tau_i+\mathfrak m c_i$. Keep the same two trial coefficients in all three traces.

For each of the following periods there exists $g_N^*>0$ such that the bounds hold simultaneously at every indicated bare mass and every $0<g<g_N^*$.

| Period | Bare masses |
|---|---|
| $N=36$ | $|m|\le 1/2592$ |
| $N\ge39$, $3\mid N$ | $-840\le N^4m\le-760$ |

At the original full-spectator fit, $r_1=0$, $r_E=-r_B$ and
$$
 2130<\frac{N^8}{g^2}r_E<2450.
$$
With both trial coefficients free,
$$
 2125<\frac{N^8}{g^2}\inf_{A,\mathfrak m}
       \max\{|r_1|,|r_E|,|r_B|\}<2450 .
$$
This includes the [simple full-spectator zero](ward_all_period_roots.md) at each indicated $N\ge39$. At $N=36$ it covers the entire original bare cap.

For the ordered calculation use $h=1/N$ and the six divided [pole rows](ward_all_period_roots.md#finite-pole-determinants). In the next formulas $d_1,x_1$ include the factor $h^{-3}$ on the two odd centered rows. Write $p_B$ for the magnetic contribution to $p_0$. Its zero-spatial-momentum term is $(v_f+v_r)/2$. Its nonzero modes have the magnetic diagonal and the electric–magnetic cross term of the full spin sum, hence the arc numerator $B+fgC$ for fermion and photon directions $f,g$. The full and magnetic scalar spin differences give $N^8s_2^B/g^2=12(d_1-x_1)$ in the ordered limit because the magnetic second mixing trace vanishes there. The factor twelve restores the difference of two spin projections and the original spin–color factor six.

The scaled fitted mass and the magnetic residual at that fit are therefore
$$
 N^4\mathfrak m=\frac{d_1 x_0-d_0 x_1}{p_1 h^3 x_1-p_0x_0},\qquad
 \frac{N^8r_B}{g^2}=12\big[d_1-x_1+(N^4\mathfrak m)p_B\big]
$$
in the ordered pole units. For interval evaluation solve the first equation for $x_1$ and substitute it into the second. This gives
$$
 12\left[d_1\left(1-\frac{x_0}{d_0+(N^4\mathfrak m)h^3p_1}\right)
 +(N^4\mathfrak m)\left(p_B-\frac{p_0 x_0}{d_0+(N^4\mathfrak m)h^3p_1}\right)\right].
$$

For the minimization let $\alpha,\gamma$ be the coefficients expressing the magnetic row $(c_2^B,\tau_2^B)$ as $\alpha$ times the full scalar row plus $\gamma$ times the full temporal-gamma row. The nonzero full minor fixes both coefficients. In the ordered calculation,
$$
 \gamma=\frac{p_B}{p_0-p_1h^3x_1/x_0},\qquad
 \alpha=-\gamma\frac{h^3x_1}{x_0}.
$$
The [directed-interval replay](check_ward_all_period_roots.py) proves $42/100<\gamma<44/100$, $|\alpha|<1/500$ and $-2450<N^8r_B/g^2<-2130$ at the full fit. It uses 162 bare-mass intervals on the complete $N=36$ grid and eight mass intervals on each of the 29 inverse-period cells at $N\ge39$. The latter give $|\alpha|<1/10000$. The magnetic norm has the same shell majorant as the full norm since its unsigned arc numerator is bounded by $B+C$. The two odd rows retain their separate fourth-power tail bounds.

At each fixed period, compact convergence of all divided [marked rows][compact] is uniform in the stated mass interval. The fitted coefficients and the row relation converge uniformly by the strict full-minor bound. The interacting magnetic mixing trace enters the actual row relation throughout this transfer. All strict bounds persist after reducing $g_N^*$.

For arbitrary trial coefficients the quantity
$$
 -\alpha r_1-\gamma r_E+(1-\gamma)r_B
$$
equals the magnetic residual at the full fit. The residual triples fill this affine plane, since the full scalar and full temporal-gamma coefficient rows are independent. The least possible maximum absolute coordinate is consequently the magnitude of the full-fit magnetic residual divided by $1+|\alpha|$. Equality follows by taking the three residuals proportional to the signs of the displayed coefficients, with the overall sign of that magnetic residual. The lower bound follows from $2130/(1+1/500)>2125$.

In the ordered critical-window limit $\alpha\to0$, while the full-fit electric error tends to $3\beta_\chi$ in the displayed scaling. The minimized error has the same limit, including along the compact full-fit roots. On the prescribed running coupling $g_N^2=K/\log N$, $K>0$ fixed, the same scaled infimum instead tends to zero, uniformly for bounded $N^4m$. Use the trial coefficients $(0,0)$ and the [signed complete-channel estimate, (1)–(3)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage41_ward_20261124/mass/ordered_limit_separation.md). In its notation $u=g_N^2/146279772979200$, $b=m+u$ and $\eta=N^4\exp[-1/(1016064u^2)]$. Eventually $b\ge u/2$, $\eta N^{3/2}\le1$, $N>2\lceil u^{-1/2}\rceil+2$, and the exponential in (3) is at most $e^{-Nu/40}$. Multiplication by the scaled prefactor $N^8/(g_N^2 b)$ still gives zero in the limit.

The [running denominator and six-trace estimate](running_ward_denominator_window.md) sharpens the following upper limit on the weak-coupling interval. At
$$
 g_N^2=120\cdot146279772979200\,\frac{\log N}{N}
$$
one has $u=120\log N/N$, $b=u+m$. Uniformly on the critical bracket,
$$
 (N/3-1)\log(1+b/4)=10\log N+O((\log N)^2/N),\qquad
 \frac{N^8}{g_N^2 b}=O\left(\frac{N^{10}}{(\log N)^2}\right).
$$
The source hypotheses still hold eventually, and the three-reading infimum in the displayed scaling is at most $C/(\log N)^2$ there. Consequently the squared upper endpoint of any interval starting at zero on which the $2125$ lower bound holds cannot exceed this $g_N^2$ for all sufficiently large periods. Small absolute residuals on the running family follow here from attenuation of the three individual marks. The full-fit quotient at fixed physical normalization still requires relative control of its denominator.

OpenAI Codex, under Li Botao. Input `4c5dc3ca`, Wilson–Majorana B08/E07, [Issue 107][issue]. A separate internal OpenAI Codex reviewer, `transfer_review`, derived the magnetic trace and row relation and checked five finite real-frequency sums in another Clifford frame. A separate 103-bit interval replay covered every later period using four mass intervals per inverse-period cell. Internal reviewer `scoring` independently replayed all 162 first-period cells at 103 bits and checked the complete-channel bounds on the running and intermediate coupling families.

## The exact minimum for all six physical traces

Use the same bare-mass intervals and the same two coefficients in the full, electric and magnetic insertions. Subscripts $1,2$ denote the scalar and temporal-gamma traces. At each admitted period and all sufficiently small $g>0$,
$$
\inf_{A,\mathfrak m}\max_{\substack{i\in\{1,2\}\\ X\in\{\chi,\chi^E,\chi^B\}}}|r_{Xi}|
=\inf_{A,\mathfrak m}\max(|r_1|,|r_E|,|r_B|).
$$
The bounds $2125,2450$ above therefore apply to the six-trace optimum in the same $N^8/g^2$ units. At a minimizer, both electric and magnetic scalar errors have magnitude less than three quarters of this optimum.

**Proof.** Choose a three-trace minimizer by the sign prescription above. Its electric and magnetic temporal errors are opposite, including when $\alpha=0$. Write $t$ for the three-trace optimum, $R_{B1}^*$ for the magnetic scalar error at the full two-trace fit, and $\eta$ for the coefficient of the full scalar row when the magnetic scalar coefficient row is expanded in the two full rows. At this minimizer the full temporal error vanishes, so
$$
 r_{B1}=R_{B1}^*+\eta r_1,\qquad
 r_{E1}=-R_{B1}^*+(1-\eta)r_1,\qquad |r_1|\le t .
$$
The finite bounds proved below are
$$
 -18000<N^9 R_{B1}^*/g^2<-9000,\qquad 49/100<\eta<51/100 .
$$
Hence $\max(|r_{B1}|,|r_{E1}|)/t<51/100+18000/(36\cdot2125)<3/4$. The converse inequality between the infima follows by restriction to the three rows.

**Scalar projection.** In the divided units above let $e,b,c$ be the even centered electric diagonal, magnetic diagonal and mixed slopes. Their nonzero modes have the multipliers $-E\,du,-B\,du,-C\,dv$, respectively, times the positive pole weight. Here $du=\alpha(1-u)(1+v)+\beta(1+u)(1-v)$ and $dv=\alpha(1+u)(1-v)+\beta(1-u)(1+v)$ are the two positive arc multipliers of the [pole calculation](ward_all_period_roots.md#finite-pole-determinants), with its energy meanings of $\alpha,\beta$. The corresponding zero modes are $s_m(v_f-v_r)$, $s_m(v_f-v_r)/2$, and zero. Thus $d_0=e+2c+b$, $x_0=e+c$. The magnetic scalar divergence and mixing slopes are $b+c,c$. Let $p_{1B}$ be the magnetic part of the full scalar mass row $p_1$. Eliminating the mixing coefficient gives, in the ordered calculation,
$$
\begin{aligned}
\frac{N^9 R_{B1}^*}{12g^2}
 &=\frac{b[(e+b-2c)/h^4]-[(b-c)/h^2]^2}{x_0}
  +(N^4\mathfrak m)h^2
       \left[\frac{p_{1B}}{h^3}-\frac{p_1}{h^3}\frac{c}{x_0}\right],\\
\eta&=\frac{c-p_{1B}h^3x_1/p_0}{x_0-p_1h^3x_1/p_0}.
\end{aligned}
$$
Indeed $(b+c)x_0-d_0c=eb-c^2=b(e+b-2c)-(b-c)^2$. The two divided odd mass rows have zero modes $(v_r-v_f)/(2h^3)$ and $(v_f-v_r)/(2h^3)$ for magnetic and full insertions. Their nonzero-mode scalar residues are $x/h^3$ times $B(1-u)(1+v)$ and $(B-E)(1-u)(1+v)$, with the same pole weight. The mean-value theorem for the exponential encloses the divided difference of the zero-mode powers.

**Cancellation and truncation.** Here $Y_i=(1-\cos k_i)/h^2$, $W=\sum_{i\;\mathrm{spatial\ axes}}Y_i$, and the mark numerators $E,B,C$ have likewise been divided by $h^2$. Write $s=h^2$, $S_f=N\sinh E_{\rm f}$ and $S_g=N\sinh\omega$. The Wilson identities give
$$
\begin{aligned}
\frac{EB-C^2}{s^2}
 &= B\left[
   \frac{1+sW/2}{S_f^2}
     \sum_{i<j\;\mathrm{spatial\ axes}}Y_iY_j(Y_i-Y_j)^2
      +sE(x/h^3)^2\right],\\
\frac{E+B-2C}{s^2}
 &=\frac{[(E-B)/s]^2+4(EB-C^2)/s^2}{E+B+2C},\\
\frac{\alpha-\beta}{s}
 &=\frac{[s^2(N^4m)^2-W^2-\sum_{i\;\mathrm{spatial\ axes}}Y_i^2]
                  (\cosh E_{\rm f}+\cosh\omega)}
          {2(1+m+sW)(\alpha+\beta)} .
\end{aligned}
$$
For the first identity insert $C=BS_g/S_f$, $S_f^2(1-x^2)=\sum_{i\;\mathrm{spatial\ axes}}Y_i(2-sY_i)$, and expand. The last identity uses $\alpha^2-\beta^2=S_f^2-S_g^2$. If the interval for the mark denominator includes zero, use the undivided difference at positive $h$. From $du-dv=2(\alpha-\beta)(v-u)$ and $h(\alpha-\beta)=\sinh(E_{\rm f}-\omega)$, the quotient $(du-dv)/s^2$ is enclosed by multiplying the interval with endpoints $u,v$ by
$$
 \frac{2}{3}\left(\frac{\alpha-\beta}{s}\right)^2
 \frac{\operatorname{arsinh}(h|\alpha-\beta|)}{h|\alpha-\beta|},
$$
with quotient one at zero.

On a discarded spatial shell $\ell=\max_i|j_i|\ge43$, $8\ell^2\le W\le60\ell^2$. The original pole estimates give $E\le960\ell^2$, $B\le240\ell^2$, $C\le3960\ell^2$, $|du|\le1216\ell$ and $|x/h^3|\le3125\ell^3$. The summed shell pole weight is at most $3\ell e^{-29\ell/18}$. The last dispersion identity gives $|(\alpha-\beta)/s|<11000\ell^3$, since $2(1+m+sW)(\alpha+\beta)\ge87\ell/10$ and $\cosh E_{\rm f}+\cosh\omega\le13$. The clock quotient is therefore at most $2(11000)^2\ell^6 e^{-4\ell/9}/3$.

For $h\ell\ge1/10$, $(E+B+2C)/s^2\le9120\cdot10^4\ell^6$. For $h\ell<1/10$, each $1-sY_i/2>9/10$ and $E\ge18W/5$. In the factored expression use $|(E-B)/s|\le4W^2$, $B/(E+B+2C)\le1$, $S_f^2\ge16\ell^2/9$ and $\sum_{i<j\;\mathrm{spatial\ axes}}Y_iY_j(Y_i-Y_j)^2\le W^4/2$. Together these give $|E+B-2C|/s^2<5\cdot10^8\ell^6$. The absolute shell bound for $(e+b-2c)/h^4$ is consequently
$$
 2\cdot10^{12}\big(\ell^8 e^{-29\ell/18}+\ell^9 e^{-37\ell/18}\big).
$$
For $(b-c)/h^2$ use $1/(8\ell^2)$ times this majorant plus $3\cdot10^7\ell^6 e^{-29\ell/18}$, since $s\le1/(4\ell^2)$. Summing by the first consecutive-term ratio bounds the two omitted tails by $3/10^5$ and $2/10^9$, respectively. The odd rows and undivided slopes obey the original shell majorants.

The [Arb replay](check_ward_all_period_roots.py) checks both strict finite bounds on 162 cells at $N=36$ and 232 cells covering all later critical brackets. At each fixed period, the nonzero full minor and compact convergence of the signed marked rows transfer both bounds uniformly in the stated bare mass. At $h=0$ both pole energies after division by $h$ equal the spatial momentum length, at least $2\pi\ell$. The shell exponent $29/18$ can then be increased to $4$ and the additional $4/9$ to $2$. Dominated convergence of the divided sums and the explicit factors of $h$ in the zero modes and mass term give, uniformly on the critical bracket,
$$
 -10182.542098
 <\lim_{N\to\infty}\lim_{g\downarrow0}\frac{N^9R_{B1}^*}{g^2}
 <-10182.542097 .
$$

Wilson–Majorana B08/E07, [issue 107][issue], input 9242e777. Human operator Li Botao, calculation by OpenAI Codex. Internal Codex reviewer scope_review independently checked the two cancellations and shell tails. Internal Codex reviewer transfer_review replayed 152 mass/period cells and independently checked the six-trace minimum. The running-law denominator and the gauge-integrated negative endpoint remain open.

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
