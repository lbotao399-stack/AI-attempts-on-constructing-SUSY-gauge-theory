# Two intervals for the zero-energy selection

Fix the original cutoff sequence $N_j$ and its shifts $N_j+\ell K$ before choosing the coupling. Write
$$
 I=[0,T],\quad J=[c,T],\quad T=R_x/8,\quad c=C_1,\quad 1\le c<T,
 \qquad d_i=3^i,\quad \mathcal V_i=3^{4i}.
$$
Here $k$ denotes the positive **stride** called $k'$ in Vacuum, so $L^K=3^k$ and $\rho=3^{-4k}$. At each period exponent $i$ and shift $\ell$, use the original fixed-volume cutoff limits
$$
 r_{i\ell}=D^P_{i\ell}/D_{i\ell},\qquad e_{i\ell}=-m_{i\ell}/a_{i\ell},\qquad
 H_{i\ell}=M_0-V_0^{-1}\log D_{i\ell},\quad V_0=(n_0d_i)^4 .
$$
Use the continuous extension of the ratio. The finite exceptional sets can include the endpoints and the zeros of $D$. Give the other readings finite representative values there with $H\ge0$ and the trace coefficient in its stated range. The $a_{i\ell}$ are translation coefficients in the algebra. The microscopic lattice spacing has a separate meaning.

**Claim.** Under the physical hypotheses below, some strictly increasing sequence $s$, independent of $\delta$, satisfies
$$
 \forall n,\ell,\qquad \int_J |e_{s(n),\ell}|<2^{-n},\qquad
 \int_J\sum_{n\ge1}|e_{s(n),0}|\le1 .
$$
For almost every $\delta\in J$ a strictly increasing $k_\delta$ gives uniformly bounded shift-zero deficits on $f=s\circ k_\delta$. Each fixed shift has an absolutely summable energy series along $f$ at this same $\delta$. The original $m_{f(n),0}(\delta)$ tend to zero. Every further common physical realization specified in §5 has
$$
 \sum_n |m'_n|<\infty,\qquad
 \lim_n\lim_N\mathcal H_{n,N}=0,\qquad m=\widetilde m=0 .
$$
Here $m'_n$ is the box coefficient of that refinement and $\mathcal H$ is the weighted fine Hessian sum of 40. The first assertion about the original representatives needs no Hessian inputs.

This repairs an application of the single-measure results in [the single-measure analysis](../../mass_gap_coincident_and_separated_ward_measurements_20261229/Energy/README.md). Their abstract proofs remain valid. The [scalar example](COUNTEREXAMPLE.md) tests both direct substitutions. Labels and exact source lines are in [SOURCES.tsv](SOURCES.tsv).

## 1. Physical inputs

* **Common data.** Use A with antiperiodic spin and the **same-period** P with periodic spin and the two anticommuting gauge transitions giving only $b_{12}=1$. Use A's numerical bare coupling, waves, scalars and field coefficients for both. P insertions are divided by $\mathcal Z_A$, hence $w_P(1)=r$. The smaller fixed P in Gap Application §1 has a different purpose. Vacuum lines 91–169, 230–231 and 330–344 specify the comparison, the limiting order $0\le D^P\le D$, and the base lower bound. Require the extended ratio to have a derivative continuous on $I$, to be at most one there and to have only finitely many nonpositive points if positive somewhere. The latter follows from nonnegativity and analyticity. For each $i<k$ require a positive lower bound independent of $\ell,\delta$. These are the fields of **Analytic**.
* **Cutoffs.** **Cutoff** requires uniform convergence on $I$ of the normalized numerators and denominators for each period and shift, continuous limits and the quotient formula off the finite sets. For $x\in J$ the smaller-box argument $f_j(x)$ tends within $I$ to $f_*(x)\in[x-c,x-1]$, with $f_*$ continuous and strictly increasing there. The two finite ratios at $(i+k,\ell,x)$ and $(i,\ell+1,f_j(x))$ agree when both denominators are nonzero, by the identification in Vacuum (15)–(16). The array index $j$ refers to the same prescribed sequence. Its interpretation as actual depths and the normalization are source obligations.
* **Deficits and sign.** **Estimates** uses measurable $H$, almost-everywhere strongly measurable $e,\varkappa$, and $0<p\le\varkappa\le b$ on $I$. Vacuum (13) permits $p=(398/399)\pi^2/3,\ b=(400/399)\pi^2/3$. Require $H\ge0$ almost everywhere, $\theta>0$ and uniform constants $C,D_*$ with
  $$
    \int_I e^{\theta H_{i\ell}}\le D_*,\qquad
    |e_{i\ell}|\le C e^{\theta H_{i\ell}/2}\quad\text{almost everywhere}.
  $$
  Require the exponential integrable. Vacuum Lemma 6 uses the analytic factorization, small cells and calibration (19)–(21). Also require the compactness used in Lemma 7. For varying increasing exponents, shifts and displacements avoiding all the finite bad sets, bounded deficits give a subsequence with $m_i\to m_0\le0$ and $a_i\to a_0>0$. A sign only for limits at one fixed displacement would not suffice.
* **Current and trace.** Use the four independent spin matrices $t^\nu_{\alpha\dot\alpha}=(\gamma_\nu C^{-1})_{\alpha\dot\alpha}$ of Algebra (3). The **Ward** data in §2 are needed at regular points of positive ratio, on the original boxes and again for the claimed refined readings. They use the full reflected pair in the original normalization. Conservation on P, the absolute A plateau, the limiting stress comparison and the derivative in terms of stress are inputs. See Vacuum (9)–(14) and its lines 689–708.

## 2. One ratio and two inequalities

Suppress $i,\ell,x$. Write $\Theta_{\mu\nu}$ for the number $(w_P-r\omega_A)(\Theta_{\mu\nu}(1))$. For a partition at localization scale $q$, put $\chi_j=\int\chi_j(\cdot)$, so $\sum_j\chi_j=\mathcal V_i$. In component $\mu$, the A expression equals $m\chi_j t^\mu$. The P expression is minus the one with complementary test $1-F_j$, which vanishes by conservation. This test is allowed on P alone. The sum of P minus $r$ times A is therefore $(-rm\mathcal V_i)t^\mu$ for every $q$.

The physical comparison supplies the limit $\sum_\nu(a\Theta_{\mu\nu})t^\nu$ as $q\to\infty$, allowing the errors in Vacuum (12). By uniqueness and matrix independence,
$$
 \Theta_{\mu\nu}=r(-m/a)\mathcal V_i\delta_{\mu\nu},\quad
 \sum_\mu\Theta_{\mu\mu}=4r e\mathcal V_i,\quad
 r'=-\varkappa\sum_\mu\Theta_{\mu\mu}=-4\varkappa\mathcal V_i e r .
$$
Here $a>0$. **Ward** uses real coefficients and real-linear independence of complex matrices. If the raw stress readings are complex, one must first justify the real representation, for example by uniqueness under complex independence in the physical comparison. The derivative before substitution is the limiting trace input. Its derivation from the regulated trace expansion remains external.

For $x\in J$, exclude the finite bad set of the new box and the preimage within $J$ of the old bad set. The preimage is finite by injectivity. Both limiting denominators are then nonzero. Uniform convergence and continuity give eventual nonvanishing of the finite denominators at the moving arguments and yield
$$
 r_{i+k,\ell}(x)=r_{i,\ell+1}(f_*(x)).
$$
Continuity gives this identity everywhere on $J$. There is no claim of convergence of the finite quotients at the exceptional points.

The exponential bound makes $e,\varkappa e,\varkappa e^-$ integrable on $I$, with $e^-=\max(-e,0)$. A positive witness for the ratio is available in each base period and then at $c$ by the shift from the preceding positive period. For a nontrivial ratio, off finitely many points the log derivative is the integrable function $-4\mathcal V_i\varkappa e$. On any positive subinterval away from those points its integral bounds the change of the log. The ratio cannot approach zero at a finite excluded endpoint. Propagating through this finite set and inducting in $i$ gives positivity on all of $I$.

Put $v_{i\ell}=-\log r_{i\ell}/\mathcal V_i$. Its continuous derivative agrees with $4\varkappa_{i\ell}e_{i\ell}$ off the finite set. Thus
$$
 v_{i\ell}(x)-v_{i\ell}(y)=\int_y^x 4\varkappa_{i\ell}e_{i\ell},\qquad 0\le y\le x\le T .
$$
For $x\in J$, take $y=f_*(x)$ on the old box. Since $\mathcal V_i/\mathcal V_{i+k}=\rho$,
$$
 v_{i+k,\ell}(x)\le\rho\left(v_{i,\ell+1}(x)+4b\int_I e_{i,\ell+1}^-\right).
 \tag{A}
$$
Taking $y=c,\ x=T$ gives
$$
 \left|\int_J4\varkappa_{i\ell}e_{i\ell}\right|
 =|v_{i\ell}(T)-v_{i\ell}(c)|\le u_{i\ell},\qquad
 u_{i\ell}=\sup_J v_{i\ell}.
 \tag{B}
$$
Both endpoint values lie in $[0,u_{i\ell}]$. The shift in (A) may reach $0$. The left endpoint in (B) is exactly $c$.

## 3. Uniform estimates with the original errors

Write $E_i=\sup_\ell\int_I e_{i\ell}^-$, $U_i=\sup_\ell u_{i\ell}$. The exponential bounds give $E_i\le CD_*$. For any fixed $K_0$, the negative part tends uniformly to zero on the good sets $H\le K_0$. Otherwise take increasing bad exponents and their offending shifts and couplings. Compactness gives a sublimit with $-m_0/a_0\ge0$, contradicting a fixed negative excursion. The countable union of exceptional points has zero measure. On $H>K_0$, use $e^-\le C e^{-\theta K_0/2}e^{\theta H}$. For each $\varepsilon>0$ and fixed $K_0$, eventually
$$
 E_i\le T\varepsilon+CD_* e^{-\theta K_0/2}.
$$
First choose $K_0$ large, then $\varepsilon$ small and $i$ sufficiently large. Thus $E_i\to0$.

Compactness of $J$ gives finite $u_{i\ell}$. The initial bounds and (A) give boundedness over $\ell$ at each $i$ by induction, before taking the real supremum. Hence $U_{i+k}\le\rho(U_i+4b E_i)$. Once $4\rho bE_i\le(1-\rho)\varepsilon$, iteration in each residue class bounds the tail by $\varepsilon$ plus a geometric multiple of a finite initial maximum. Thus $U_i\to0$.

With $e^+=\max(e,0)$, (B) gives $4p\int_J e^+\le u_{i\ell}+4b\int_J e^-$. Only now restrict the nonnegative integral from $I$ to $J$. This proves
$$
  \int_J|e_{i\ell}|\le \frac{U_i}{4p}+(1+b/p)E_i=:B_i\longrightarrow0
  \tag{C}
$$
uniformly in the actual shifts. The Lean proof uses the separate pinned negative-tail, fixed-stride and signed-mean lemmas. It never calls the single-measure conclusion with an altered recurrence.

## 4. Summable choice and the same displacement

Choose $s(n)$ strictly increasing so that $E_{s(n)},U_{s(n)},B_{s(n)}<2^{-n}$, starting at $n=0$. This uses three deterministic eventual estimates. The integrated sum starting at $n=1$ in the claim is at most one by (C) and integration of the nonnegative series. The same integral estimate holds for any prescribed sequence of shifts. For almost every $\delta\in J$, countable intersection gives
$$
   \forall \ell\in\mathbb N,\qquad \sum_{n\ge0}|e_{s(n),\ell}(\delta)|<\infty .
$$
The conull claim concerns each **fixed** shift. It gives no pointwise supremum over shifts.

By $\theta H\le e^{\theta H}$, Fatou along that same $s$ gives finite lower limit of $H_{s(n),0}$ almost everywhere. Intersect with the full-measure set excluding all finite bad sets and with the construction's good set for this particular $s$. Fix a remaining $\delta$ and pass to an increasing $k_\delta$ along which the deficit is bounded. The inner interval has positive measure. Every further increasing choice preserves absolute summability and the deficit bound. In particular $e_{f(n),0}(\delta)\to0$. If $|m_{f(n),0}(\delta)|$ stayed away from zero on a subsequence, compactness would give a further limit $(m_0,a_0)$ with $a_0>0$. Passing in $-m/a$ forces $m_0=0$, a contradiction. No convergence of the original $a_{f(n),0}$ is required here.

## 5. Refined readings and the two-current plateau

At $x_* = x_{\rm ref}+\delta$, refine periods to $i_n=f(j(n))$ and take the common cutoff limits at each of those periods. Use Symmetry §6 and Common (1), (4). The common depths can have different indices in the two prescriptions. Their physical spacings and numerical bare couplings must agree. Analytic limits $D,D^P,\beta'$ of the original fixed sequence persist on subsequences. At a good $\delta$ these give the same ratio, derivative and $\varkappa$. This physical identification is required of the refined **Ward** input. Lean binds it to the very same functions $r_{i_n,0},\varkappa_{i_n,0}$ at $\delta$.

For new box readings $(m'_n,a'_n)$ with $a'_n>0$, the two calculations of the derivative give
$$
 -4\varkappa\mathcal V_{i_n}e_{i_n,0}(\delta)r
 =-4\varkappa\mathcal V_{i_n}(-m'_n/a'_n)r .
$$
The coefficient is nonzero by positivity. **Selected.identify** proves $e_{i_n,0}(\delta)=-m'_n/a'_n$ without assuming equality of the two pairs of coefficients. If $a'_n$ converges to a finite limit, its boundedness gives $\sum_n |m'_n|<\infty$.

For the Hessian use the uncentered full current pair of 40, with the old vector and its reflected conjugate in the same numerical coordinates. Fix $\int g=1$, a nonzero spin entry $z$ of $t^\nu$, and a plateau $F=1$ near the support of $g$. The centered difference of $F$ misses the spectator on the cutoff tail. The **Sprint40.Probe** data require the original marked inverse identity, axial minors, unprojected source factorization, and weighted site-local cancellation. The supplied limit of the four direct components summed together is $m'_n z$ for each retained box. Supply also its limit $mz$ in the periods. The original source interpretation and these profile limits remain physical hypotheses.

In a single relative distribution $G_{\mu\lambda}$, take $K(y)=y_\nu\chi(y)$, with $\chi=1$ near zero. The matrix $G_{\mu\lambda}(\partial_\mu\partial_\lambda K)$ has column sums $\delta_{\lambda\nu}mz$ and row sums $\delta_{\mu\nu}\widetilde m z$ by the two conserved separated collars. The exchange sign cancels the sign of the relative derivative in the second orientation. These are the two **Collar** hypotheses. Summing in either order gives $(m-\widetilde m)z=0$. This fixes only the difference. **Plateau.solve** applies the unchanged **Sprint40.selectedPlateau** with the proved energy convergence, the identified energy values and that collar relation. It passes from the direct sum to the observed Hessian sum, yielding the claimed iterated limit and $m=\widetilde m=0$.

**Inputs.selectedPlateau** covers every such further realization and allows an additional conull predicate depending on $s$. **Inputs.application** additionally needs existence of common physical probes on a refinement for almost every displacement of each prescribed sequence, after any qualifying bounded-deficit thinning. It returns those probes with the bound and limits. Neither formulation constructs these probes, the full twisted estimates, the local physical theory, or a global annihilation or mass-gap theorem.
