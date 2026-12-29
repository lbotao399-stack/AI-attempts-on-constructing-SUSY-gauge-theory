# Zero energy on the full displacement interval

## Statement and inputs

Keep the constants, fields and hypotheses of *Vacuum* §§1–6, with the original first-box choice of $n_0$. In particular use the same period, depth, numerical bare coupling, field coefficients and compensating scalar in A and P. A has antiperiodic spin on all axes. P has periodic spin and only the magnetic twist $b_{12}=1$. The comparison functional $w_P$ is divided by $\mathcal Z_A$. The fixed smaller P torus used later in *Gap Application* §1 has a separate role.

Write $x_{\rm ref}$ for the original reference, $x$ for an integration point and $h$ solely for the stride in what follows.
$$
 I=[0,T],\quad J=[c,T],\quad T=R_x/8,\quad c=C_1,\quad
 h=k'=kK,\quad L=3^k,\quad \rho=L^{-4K},\quad
 \mathcal V_i=3^{4i},\quad V_0(i)=n_0^4\mathcal V_i .
$$
Fix **one** sequence $N_j$ as in *Vacuum* §5, before choosing a displacement. At each fixed period $3^i$ and shift $\ell\ge0$, take the analytic limits of $D,D^P,\beta_q$ along $N_j+\ell K$ for all fixed levels $q$. Subscripts $i,\ell$ on these limits will sometimes be suppressed. Define
$$
 r=D^P/D,\quad v=-\mathcal V_i^{-1}\log r,\quad
 H=M-V_0(i)^{-1}\log D,\qquad
 p=\frac{398}{399}\frac{\pi^2}{3},\quad b=\frac{400}{399}\frac{\pi^2}{3}.
$$
Use the analytic extension for $r$. For integration give $H$ any finite nonnegative value at denominator zeros, which are excluded from physical selections. At regular interior points the fixed-box data are
$$
 e=-m_i/a_i,\qquad a_i>0,\qquad
 r'=-4\varkappa\mathcal V_i e r,\qquad p\le\varkappa\le b.                 \tag{1}
$$
These are *Vacuum* (8)–(14). The periodic complement gives zero P flux. Subtracting $r$ times the A partition-of-unity flux gives $-rm_i\mathcal V_i t^\mu$, so the stress difference is $re\mathcal V_i\delta_{\mu\nu}$. Contracting the four diagonal entries with $-\varkappa$ gives the stated sign. The trace coefficient $\varkappa=(\pi^2/3)\beta'_\infty$ is fixed by the analytic cutoff sequence. Indeed fixed-level derivatives converge by local holomorphic convergence, and the remainder from level $q$ to any higher level is bounded by $1/[399(1+\log x_q)]$ by *Box* (18)–(19). This also supplies measurability. No analytic continuation of $\varkappa$ is needed.

Set $e^\pm=\max(\pm e,0)$ and
$$
 E_{i\ell}=\int_I e_{i\ell}^-,\quad E_i=\sup_\ell E_{i\ell},\quad
 u_{i\ell}=\sup_J v_{i\ell},\quad U_i=\sup_\ell u_{i\ell},\quad
 B_i=\frac{U_i}{4p}+(1+b/p)E_i .
$$

**Proposition.** The extended ratios belong to $(0,1]$ everywhere on $I$. Uniformly in the shifts,
$$
 0\le v_{i\ell}(x)\le U_i+4bE_{i\ell}\quad(x\in I),\qquad
 \int_I |e_{i\ell}|\le B_i,\qquad U_i,E_i,B_i\longrightarrow0.             \tag{2}
$$
For **any** strictly increasing deterministic $s$ with $B_{s(n)}<2^{-n}$, almost every $\delta\in I$ admits a subsequence of these periods with bounded A and P deficits at shift zero and summable energies at each fixed shift. Every old A four-space limit obtained by the original cutoff-first construction along further refinements at this same $x_*=x_{\rm ref}+\delta$ has $e=0$ and $m=\widetilde m=0$. The conull set may depend on $N_j$ and $s$, and the bounded-deficit subsequence may depend on $\delta$. The existence of the physical limits uses the original compactness and field inputs specified below.

## Proof

**Removal and the shift.** By *Target* §1 the A denominator is nontrivial. Its real zeros in $I$ are finite. By *Vacuum* Lemma 2, $0\le D^P\le D$ on $I$ after the fixed-period cutoff limit. At a zero of order $d$ of $D$, a numerator of order less than $d$ would give an unbounded quotient even on a one-sided real approach. Hence division is removable, including at either endpoint. An identically zero numerator would give the zero extension at this stage. Continuity gives $0\le r\le1$ everywhere.

For $x\in J$, the smaller-box arguments $f_j(x)$ in (15)–(16) converge to a continuous strictly increasing $f(x)\in[x-c,x-1]$. Omit zeros of the larger limiting denominator and preimages under $f$ of zeros of the smaller one. This omits finitely many points. Uniform convergence on $I$ and continuity give convergence even at the moving arguments, with both denominators eventually nonzero. Divide there, pass to the limit and extend by continuity to obtain
$$
 r_{i+h,\ell}(x)=r_{i,\ell+1}(f(x))\qquad(x\in J).                       \tag{3}
$$
This makes no assertion about convergence of finite quotients at common zeros.

**The left endpoint.** For $i<h$, Lemmas 1–3 give
$r\ge\exp[-(A_1+M)V_0(i)]$, hence $v\le(A_1+M)n_0^4$.
Induct on $i$ for all shifts at once. The preceding period in (3) supplies strict positivity on $J$. On the positive set away from denominator zeros define $e$ by (1). It agrees with every admissible box reading there. Use finite measurable representatives on the exceptional points, including the endpoints. Until positivity is proved the possible remaining ratio zeros are finite by analyticity and the positive witness at $c$. Lemma 6(a,b) with $\eta=\theta_0/2$ gives integrability on this regular set independently of the values at those points.

In fact only $\int_0^c e^-<\infty$ is needed in the induction step. If there were a last zero $z<c$, then on every $[x,c]$ with $z<x<c$ the logarithm of the extended positive ratio is $C^1$, even across zeros of $D$. Its derivative gives $v'=4\varkappa e$ off the exceptional set. Classical integration on this compact segment gives
$$
 v(x)+4\int_x^c\varkappa e^+
    =v(c)+4\int_x^c\varkappa e^-\le v(c)+4b\int_0^c e^- .
$$
The right side is finite independently of $x$. Continuity of $r$ and $r(z)=0$ force $v(x)\to+\infty$ as $x\downarrow z$, a contradiction, also when $z=0$. Thus $r>0$ on $I$. The zero orders of $D^P$ and $D$ now agree. The extended $v$ is real analytic near $I$ and nonnegative on $I$. For **every** $0\le y\le x\le T$,
$$
 v(x)-v(y)=4\int_y^x\varkappa e .                                      \tag{4}
$$
The endpoint values are analytic values. The integrand agrees almost everywhere with a continuous derivative. No pointwise Ward identity at a zero is invoked. In particular, applying (4) back to the whole left segment gives the quantitative estimate for $i\ge h,\ 0\le x\le c$
$$
 r_{i,\ell}(x)\ge r_{i-h,\ell+1}(f(c))
    \exp\!\left(-4b\mathcal V_i\int_x^c e_{i,\ell}^-\right)>0,
$$
where $f$ is the shift for this pair of periods. The integral uses the larger box.

**The two measures.** Lemma 6 bounds $\int_I\exp(\theta_0 H)\le C$ and $|e|\le C_*\exp(\theta_0 H/2)$ a.e. Thus $E_i\le C_*C$. On $H\le R$, let $\omega_i(R)$ be the supremum of the regular negative parts over all shifts and displacements, with empty supremum taken as zero. Lemma 7 gives $\omega_i(R)\to0$ for fixed $R$, using compactness and the sign of the four-space flux even for varying displacements. Splitting the integral at $R$ gives
$$
 E_i\le T\omega_i(R)+C_* C e^{-\theta_0 R/2},\qquad \limsup_i E_i\le C_* C e^{-\theta_0 R/2}
$$
for fixed $R$. Sending $R$ to infinity proves $E_i\to0$.

For $x\in J$, (3) and (4) give
$$
 v_{i+h,\ell}(x)=\rho\left(v_{i,\ell+1}(x)-
        4\int_{f(x)}^x\varkappa_{i,\ell+1} e_{i,\ell+1}\right)
 \le\rho(u_{i,\ell+1}+4b E_{i,\ell+1}).
$$
The integral may enter $[0,c)$. The base bound and induction give finite shift suprema before taking $U_{i+h}\le\rho(U_i+4bE_i)$. For $i=r_0+mh,\ 0\le r_0<h$,
$$
 U_i\le\rho^m(A_1+M)n_0^4+4b\sum_{q=1}^{m}\rho^q E_{i-qh}.
$$
Any fixed initial segment of the sum tends to zero and the remaining tail after $Q$ is at most $4b C_*C\rho^{Q+1}/(1-\rho)$, including the prefactor. Hence $U_i\to0$.

**Extension with the identical cost.** The inner trace has absolute value at most $u_{i\ell}$ by (4) at $c,T$. On the full interval the useful identity is
$$
 v(x)+4\int_x^T\varkappa e^+
       =v(T)+4\int_x^T\varkappa e^-\le u_{i\ell}+4b E_{i\ell}.           \tag{5}
$$
Drop the integral on the left for the bound on $v$. At $x=0$ drop $v(0)\ge0$, use $p\le\varkappa$, then add $E_{i\ell}$ to obtain (2). In particular
$$
 -4bE_{i\ell}\le\int_I4\varkappa e=v(T)-v(0)\le u_{i\ell}.               \tag{6}
$$
The upper bound alone suffices. No replacement of the two-sided inner trace by the same two-sided bound on $I$ is valid in general.

**Common displacement.** Select $s$ before $\delta$ using (2). Any sequence satisfying the stated bound works, including any sequence satisfying the three geometric bounds on $U_i,E_i,B_i$. For any prescribed shift function $\ell(n)$, Tonelli gives
$$
 \int_I\sum_{n\ge1}|e_{s(n),\ell(n)}|\le\sum_{n\ge1}2^{-n}=1.
$$
Intersect the conull sets for the countably many constant shifts. This gives summability for each fixed shift on the same set. A predetermined countable list of varying shift functions can also be included. More generally, for prescribed finite sets $F_n$ with $\sum_n 2^{-n}\operatorname{card}(F_n)<\infty$, integrate the sum over $n$ and $\ell\in F_n$. On a single conull set every choice from these sets, even one depending on $\delta$, then gives an absolutely summable series. This gives no pointwise supremum over all shifts.

Use Fatou on the very same $s$ with $\exp(\theta_0 H_{s(n),0})$ to obtain finite liminf a.e. Remove the two endpoints, all the denominator zeros, the exceptional sets from Tonelli and Fatou, and those of *Target* §2 and *Original* §1 step 2 for this prescribed sequence. Indeed $t=\delta/R_x$ lies in $(0,1/8)$ throughout the open interval. These sources require no lower cutoff $c$ there. Fix a remaining $\delta$. Thin $s$ to $f_\delta$ with $H_{f_\delta(n),0}(\delta)\le H_\delta<\infty$. All further thinnings preserve summability and this bound.

With the **same** $M$, put $H^P=M-V_0^{-1}\log D^P$. Off the common zeros
$$
 H^P-H=n_0^{-4}v,\qquad
 \int_I e^{\theta_0 H^P}\le C\exp\!\left[\theta_0 n_0^{-4}(U_i+4bE_i)\right].
$$
Thus P deficits are bounded along the same choice and their difference from A tends to zero. This concerns compensated partition functions. At each retained fixed period the A denominator eventually exceeds half its positive limit by *Target* (2), with onset depending on the period. The same elementary assertion holds for the positive P denominator.

One can even bound both deficits for **every fixed shift on one thinning**. Apply Fatou instead to
$\sum_{\ell\ge0}w_\ell\exp(\theta_0 H_{s(n),\ell})$, with
$w_\ell=1/[(\ell+1)(\ell+2)]$. Its integral is at most $C$ by Tonelli and telescoping. Along a single thinning where the sum is at most $K_\delta<\infty$,
$H_{i\ell}\le\theta_0^{-1}\log(K_\delta/w_\ell)$.
The P bound follows as above. This strengthens the scalar selection only. Its bound depends on the shift.

**Physical reading.** The printed statements of *Vacuum* Theorem 1, *Symmetry* Proposition 1 and *Gap Application* (1) use $J$. For the extension repeat the selection argument of *Symmetry* §6 with (2) and the preceding full-measure set. This replaces both the choice from (23) and the exclusion of the exceptional set for Theorem 1 on $J$. *Original* steps 3–4 only refine the retained sequences. *Common* §1 selects from the retained old depths, one per plateau, with exactly $a^2_{N_2}=a^1_N,\ \beta^2_{N_2}=\beta^1_N$ in scheme notation. The integer depths may differ. At this fixed coupling take nested common depth refinements over the retained periods, finite-level data and countable dense test lists. Take an increasing diagonal of the depths, so that each fixed row eventually stays in its own subsequence. Use the original bounds to extend to all allowed tests. Form the limits at each fixed period **first**. Extract the four-space limits from these box limits as in *Volume* §4. No convergence on a growing-period diagonal is used.

On any such refinement a new box pair $(m'_i,a'_i)$ in the original convention satisfies (1) with the same $r,r',\varkappa$. Cancel the nonzero $-4\varkappa\mathcal V_i r$ at this fixed regular point. Then $-m'_i/a'_i=e_{i0}(\delta)$, even if the pair itself was not fixed by the initial analytic selection. Along a common convergent physical refinement the fixed-word compactness and nondegeneracy in *Vacuum* Lemma 7 give $a'_i\to a>0,\ m'_i\to m$. Hence
$$
 \sum_i |m'_i|\le(\sup_i a'_i)\sum_i |e_{i0}(\delta)|<\infty,\qquad m=0
$$
where both sums run over the final retained periods. *Algebra* (23a,b) gives $\widetilde m=m$ on the same relative distribution. Testing the two divergences with the derivatives of $z_\nu\chi(z)$, $\chi=1$ near zero, kills the higher jets. Commuting the derivatives equates the two coefficients at a nonzero spin entry. This last step determines only their difference. The selected energy fixes the common value.

For the additional Hessian conclusion require the full old current and its reflected conjugate in the same numerical coordinates, the finite probe identity with the separated two-current expectation, and the common profile limits. With $\int g=1$, $F=1$ near its support and $t=t^\nu_{\alpha\dot\alpha}\ne0$, the centered difference of $F$ misses $g$ on the cutoff tail. Sum the four components in field order without subtracting the pair mean. The fixed-box limit is $m'_i t$, giving
$$
 a'_i t r'_{i0}=4\varkappa_{i0}\mathcal V_i r_{i0}\lim_N\mathcal H_{i,N},
 \qquad\lim_i\lim_N\mathcal H_{i,N}=0 .
$$
This corollary applies wherever those probes are realized on the same refinement. The scalar proof supplies neither their existence nor the twisted packet estimates, a prescribed coupling, an infinite-volume P law, global charge annihilation or a mass gap.

## Source key

The public sources are in the directory n1/research/overlap_adjoint_20261205 at revision efbafbcb5022c49b38caa9f1a00ebfb419678dd5. [The source register](SOURCES.tsv) lists the full filenames, blob identities and line ranges. In particular the reference for (1) and the two box ensembles is overlap_vacuum_energy_zero_dec26.md, the analytic selection is overlap_division_target_dec24.md, and the order of refinements is overlap_schedule_symmetry_dec26.md §6. The full-interval result here extends the interval in those energy statements under their physical hypotheses.
