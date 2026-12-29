# Vanishing of the supercurrent vacuum term for simple color

## 1. What vanishes, and along which limits

Fix a simply connected compact simple group and faithful link representation as in [Start](simple_start.md). Assume the hypotheses of [Trace](simple_trace.md), [Sign](simple_smooth.md) and [Periodic comparison](simple_periodic.md), including the **second** spacing prescription of [Vacuum](simple_vacuum.md). Use the same parent revision and the estimates of [Zero sections 5–7](../overlap_vacuum_energy_zero_dec26.md) as specified below. Both spin structures have trivial center background. No lower bound on an index in twisted flux is used. Write
$$
         R_x=\frac{x}{8(1+\log x)^{30}},\quad
         I=[0,R_x/8],\quad \beta_0=x+\delta,\qquad \delta\in I .
$$
We may choose $x$ sufficiently large after the first ratio. For a fixed such choice there is a finite $C_1<R_x/100$ for which the following holds. Take any sequence of depths tending to infinity. There is a common holomorphic subsequence of depths such that, for **almost every** $\delta\in (C_1,R_x/8)$, a further increasing sequence of periods exists with bounded deficits and
$$
        e=-\mathfrak m/a=0,\qquad
        \omega_\infty\big(\bar{\mathsf q}_{\dot\alpha}
                                J_{\mu\alpha}(g)\big)=0              \tag{1}
$$
for **each** four-space limit through those periods on that depth subsequence. Equivalently, the vacuum functional of this limit is invariant under the two supercurrent fluxes on the linear multiplet $\mathfrak M$. On this list the other possible scalar variations are fixed by the traces of Flux (9), since the spinor trace coefficients are nonzero by Trace. The charge action on arbitrary products requires a further estimate at infinity.

This is a conditional existence and selection result. The exceptional null set may depend on the holomorphic subsequence. The result does not assert uniqueness of the limit, a mass gap, or the number of extremal vacua. It gives neither a pointwise sign for the energy term in a finite torus nor a uniform bound below on a bare partition function for arbitrary couplings.

We give the argument in some detail. The volume step is a variant of Zero Lemma 5 and Proposition 2. By first integrating a nonnegative logarithm, the proof uses the continuum estimates only for **each fixed finite extension** of the schedule. The uniform estimates across all extensions needed here are the vacuum estimates of Vacuum and Periodic comparison.

## 2. Matching two periods

Write $L_*=3^k$ for the initial ratio and $p$ for the number of extra initial steps in Vacuum section 2. For a fixed integer $K\ge1$ and $i\ge kK$ pair the schedules
$$
            (p,i,N),\qquad(p+K,i-kK,N+K).
$$
Use $\beta^{\rm long}$ for the second fit. At the first $K$ steps of the longer schedule, [Flow (5)–(6)](simple_flow.md) give
$$
  \big|\beta^{\rm long}_K-\beta^{\rm long}_0-B K\log L_*\big|
       \le C_*+\sum_{s<K}d_s,\qquad
         B=\frac{3\mathcal C}{8\pi^2}>0 .                           \tag{2}
$$
Here $C_*$ is independent of $K,p,i,N,x$ once the initial index and ratio are fixed and $x$ exceeds the corresponding threshold. Indeed, **before** replacing the endpoint estimates in Flow by growing logarithmic bounds, the index at both endpoints is $j_0$ with fixed weights. The stationary Hessians have the uniform constants $C'_{j_0}$ including the full finer history by Flow section 3. The remaining $(1+\log n_s)/n_s$ errors are summable uniformly. Choose $K$ with $B K\log L_*>C_*+2$. Then delay by taking $x$ so large that $\sum_{s<K}d_s<1$. Increase it further so that
$$
             \beta^{\rm long}_K-\beta^{\rm long}_0
                     \in [1,C_1],\qquad
               C_1=B K\log L_*+C_*+1<R_x/100 .                    \tag{3}
$$
These choices precede the later delays. The starting side is the least allowed $n_0=32\cdot 3^j$ above $x^{1/8}$. All fixed finitely many small periods of exponent $<kK$ are within the constants allowed in the first-box proof. In fact the individual real lower bound in those boxes will not be needed here.

Put $k'=kK$. For $\delta\ge C_1$ in $I$, solve $\beta^{\rm long}_K(\delta')=x+\delta$. By (3) and Flow section 5 there is a unique $\delta'=f_{i,p,N}(\delta)$ inside $I$ with
$$
    1\le\delta-\delta'\le C_1,\qquad
      399/400\le f_{i,p,N}'\le399/398 .
$$
The restricted long solution equals the short fit at $\delta$. To see this apply Vacuum section 4 successively with the intermediate displacements at levels $K-1,\ldots,0$. They can be used on the enlarged interior disk of that proof. More explicitly, at every $a\le K$ the shift from $\delta'$ is bounded by $B K\log L_*+C_*+1$ by (2) with $a$ steps. So its absolute value is less than $R_x/4$. The same trial bounds in (8) there hold for this range, since $R_x/4=r_0^{\rm disk}/32$ for the initial disk radius $r_0^{\rm disk}=x/(1+\log x)^{30}$. The ratio of the two radii at matched levels is arbitrarily close to one as $x$ grows. Equivalently restrict by all $K$ steps at once. The difference of the centers on the suffix is the constant $c_K^{\rm long}-x$ bounded by (2) without $d_s$, and the reference $x$-arguments differ by $B_g K\log L_*$ throughout. Thus all wave and coupling uniqueness disks contain both trials as in Vacuum (8). Each matched filter, slot weight, order change and physical gauge price agrees. The torus in lattice units and the bare Wilson coefficient are identical, so both original partition functions agree there. In particular
$$
            r_{i,N}^{(p)}(\delta)
                =r_{i-k',N+K}^{(p+K)}(f_{i,p,N}(\delta)).             \tag{4}
$$
The compensation factor at level zero need not agree. It disappears from this quotient.

## 3. The family of analytic limits

Choose a common subsequence $N_j$ so that the fitted numbers at fixed levels, $D_{A,i,N},D_{P,i,N}$ and their first derivatives converge locally uniformly on the test disk for all periods and for all the schedules
$$
                  p=\ell K,\qquad N=N_j+\ell K,\qquad \ell\ge0 .
$$
This uses the normal family bounds of Vacuum and Flow at fixed level and fixed period, with countably many families. The derivatives converge on interior subdisks. At any real point with limiting $D_{A,i}>0$ all real product estimates in a box are available by subselection. Use superscript $[\ell]$ for the resulting data. With $\mathcal V_i=3^{4i}$, $V_0=n_0^4\mathcal V_i$ define
$$
 \begin{split}
       H_i^{[\ell]}&=M-V_0^{-1}\log D_{A,i}^{[\ell]},\\
       r_i^{[\ell]}&=D_{P,i}^{[\ell]}/D_{A,i}^{[\ell]},\qquad
       u_i^{[\ell]}=-\mathcal V_i^{-1}\log r_i^{[\ell]} .
 \end{split}
$$
The logarithms take real values, allowing $+\infty$ for a loss at zero. Increase the constant $M$ of Vacuum so it holds in both spins. Periodic comparison gives analytic extension of the ratio near the real interval, $0\le r_i^{[\ell]}\le1$, and neither partition function vanishes identically. There are $\lambda>0,C<\infty$, independent of both indices, such that
$$
        \int_I e^{\lambda H_i^{[\ell]}}\,d\delta
                +\int_I u_i^{[\ell]}\,d\delta\le C .                 \tag{5}
$$
Indeed bound $u$ by $n_0^4(M-V_0^{-1}\log D_P)$ outside the finite zero set, then apply Vacuum (3) for the two spins and pass to the limit. This is where a simultaneous bound over all initial extensions is important.

Write $f_{i,\ell}=\lim f_{i,\ell K,N_j+\ell K}$, with the same slope bounds by locally uniform convergence and strict monotonicity. Passing to (4) away from the zeros of the two limiting antiperiodic functions is legitimate by this convergence, and excludes at most finitely many points. Continuity of the two ratios gives
$$
       r_i^{[\ell]}(\delta)=
           r_{i-k'}^{[\ell+1]}(f_{i,\ell}(\delta)),\qquad
                       C_1\le\delta\le R_x/8 .                       \tag{6}
$$
No convergence of a quotient where both finite denominators tend to zero was used.

Off all zeros put
$$
       \varkappa_i^{[\ell]}=(\beta'_\infty)_i^{[\ell]}/B,\qquad
       e_i^{[\ell]}=\frac{\partial_\delta u_i^{[\ell]}}
                                   {4\varkappa_i^{[\ell]}} .
                                                                    \tag{7}
$$
By Trace (2) this equals $-\mathfrak m_i/a_i$ for every further convergent family in the indicated box. The slope is the limit of the fixed-level derivatives as in Running (14) and hence is measurable and bounded between two strictly positive constants. In particular the energy on the complement of this finite exceptional set is a single real measurable function. At the exceptional points assign zero for integration.


## 4. Large deficits at a fixed extension

In sections 4 and 5 **fix** $\ell$ and suppress it. We show, uniformly in the period,
$$
 \begin{aligned}
      |e_i(\delta)|&\le C_{\ell,\eta}e^{\eta H_i(\delta)}
                                        &&(\eta>0),\\
      \int_I |e_i|^p\,d\delta&\le C_{\ell,p}
                                        &&(1\le p<\infty).
 \end{aligned}                                                       \tag{8}
$$
We need only charged scalar masses and odd currents in the short-distance tests. Each has zero scalar extraction as a singleton. This avoids a change of one-point subtraction at the small cell faces in Zero Lemma 6. Use $H=H_i(\delta)$ at a point with $D_A>0$ and a further convergent family of local fields. Normalize the physical current by a unit coefficient vector in the fixed reference at zero. Its opposed current is the prescribed reflection. We use $a_i,\mathfrak m_i$ in this normalization throughout the proof of (8).

**Small cells.** Let $b=3^{-j}/2$ be a small fixed length. At some fixed level $s$ it is an integer multiple of $a_s$, and $b_s a_s\ll b$. All higher ratios are odd, so link planes of the mesh at $s$ are link planes of each finer mesh. There are $(3^i/b)^4$ cells, with an even number on each axis. Place faces on these planes. The physical functional after the cutoff limit is translation covariant and reflection positive at these planes by Positive products sections 3–5. For the fields being used there is no singleton defect in the translation correction. For estimates by reflection keep the hierarchy only at levels $\ge s$.

A product $A$ of a fixed number of these fields on separated smooth bumps in one cell with a fixed positive margin, in the reference normalization, obeys
$$
                |\omega_{A,i}(A)|
                  \le C_{\ell,b,A}\exp\{(H+M+1)(n_0 b)^4\}.           \tag{9}
$$
Indeed use Positive products (5)–(7) at the level $s$ to bound the filled assignment and then take the root of degree $(3^i/b)^4$. The traversal gain between distinct cells uses their margin, now depending on $b$. Increase $s$ if necessary. Every root meets only a bounded number of cells at any fixed cover cost by the same counting argument above (5) there. Internal joins on separated supports have the fixed marked bounds. The terminal price at $s$ for the filled assignment is a fixed exponential $e^{C_{\ell,b} V_s}$ times a single inverse vacuum factor. By Vacuum (4) the latter, after accounting for the changes in the extracted constant up to $s$, costs at most $\exp((H+M+1)V_0+C_{\ell,s}V_s)$ beyond the depth onset. The coefficient of $H$ is exactly one from the **one** division. The root therefore gives (9). The possible loss for the entire finite number of fields enters $C_{\ell,b,A}$. In particular a fixed shell and current on a bump inside this cell test $\mathfrak m_i$ by Flux (2), so
$$
              |\mathfrak m_i|\le C_{\ell,b}e^{(H+M+1)(n_0 b)^4}.      \tag{10}
$$

**Short comparisons.** Use the finite lists of shaped profiles normalized by $I_q$ in [Short distances (2)](simple_short_distance.md), at an interior level $q$ sufficiently far above $s$. The same reflected argument for a single occupied cell gives on these lists
$$
  |\omega_{A,i}(A_q)-\omega^0(A_q^0)|
        \le C_\ell e^{-c u_q^4}
              + C_{\ell,b} P_q^C M_{s,q}^{-14/5}
                                          e^{(H+M+1)(n_0 b)^4}.    \tag{11}
$$
Here $u_q=1+\log\log x_q$ as in Short distances, distinct from $u_i^{[\ell]}$ of section 3, and $\omega^0$ is the free comparison on these normalized tests. To verify (11) use the estimates of section 2 there with $M_{s,q}^{14/5}$ per required cell, terminating at $s$. The connected scalars removed from the word before reflection use levels $\ge s$ only. They transform covariantly on these planes with the same graded signs. The omitted part at levels $<s$ has bound $C_{\ell,b} P_q^C M_{s,q}^{-29/10}$ by the total-norm estimate there. Products of the retained scalars cost at most another $P_q^C$. The constants $P_q$ cover also the endpoint coordinate conversion and the normalized test shapes. Above the bottom contribution the Gaussian comparison is unchanged. If coefficients from (2) there are used, reserve the small errors in the comparison window as in that proof. This gives (11). The tests in (11) are confined to one cell with a fixed margin to its faces. Their mutual distances are of order $a_q$, paid by the short-distance estimate.

We may require
$$
               M_{0,q}\le C_{\ell,b}\exp\{2(H+M+1)(n_0 b)^4\}        \tag{12}
$$
while making (11) less than any **fixed** positive tolerance. Indeed $P_q^C\le C_{\ell,b} M_{0,q}^{1/2}$ after delay, so a sufficiently large constant times $\exp((H+M+1)(n_0b)^4)$ as a lower bound on $M_{0,q}$ suffices. Take the next interior level after that threshold. Here is the overshoot check. We can impose the growth of plateaus in Running section 6 with each weight ramp having length $o(x_s^{1/2})$ when it begins at $s$. The ramp is a fixed finite list for that pair of successive indices, so this is achieved by delaying its start. At the two sides of it the $4K_q$ exclusions have length $O((1+\log\log x_s)^5)$. Their change of $x$ including the ramp is $o(x_s)$ by Flow and the bound on $\log L$. Consecutive admissible levels thus have ratio of their $\log M_{0,q}$ tending to one, since this logarithm is $(x_q-x)/B_g$. For the fixed extension all earlier gaps have a finite cost. This proves (12).

**Coefficient of translation.** The comparison tests needed are exactly the following.

1. Use the divergence of the second free vector-spinor $T$ of [Conservation (8)](simple_breaking.md), on a separated reflected pair. At weight $7/2$ there is no lower odd label and no equation direction. Write
$$
         \Phi_q(J)=d_q V_q,\qquad |V_q|=1
$$
in the two-dimensional current coordinate space of [Flux section 3](simple_flux.md) with the free $S,T$ as basis. Use any fixed norm in which $S,T$ are the unit coordinate vectors. Conservation tested in (11) places $V_q$ arbitrarily near the unit circle on $S$ if the tolerance is sufficiently small. Indeed the divergence test kills $S$ and is nonzero on $T$. These tests are linear on the unknown input against a known shaped field. Their coefficients and the fixed changes of metric are uniform.
2. Use Flux (3) on the parity-even scalar mass with a separated second mass, both normalized at $q$. Choose the profiles with a nonzero derivative test on the free two-point function. Such tests exist by Running (16) on separated bumps with different centers in one direction. Put the mixed shells in the gaps, scaled with the masses. The right side is $a_i$ times that derivative in physical units. Each current contributes $a_q^{1/2}d_q$ in this scale comparison and the two shells each contribute $a_q^{-1}$. The translation test has the common factor $a_q^{-1}$. The left side after division by $d_q^2$ and removal of that common power is near **four** times the free derivative by Flux (5) and item 1. The right side after the same division is $(a_i/d_q^2)$ times a value bounded away from zero. In particular $a_i\ge c d_q^2$. No relative estimate on a small unknown coefficient was assumed.

On this weight the two-sided step bounds after elementary dilation give
$$
                    d_q\ge c_{\ell,\epsilon} M_{0,q}^{-\epsilon}
                            \quad(\epsilon>0).
$$
Indeed $I_q^{-1}$ contributes the transport of a fixed unit vector with dilation $M_{0,q}^{-1/2}$ and invertible factors of cost at most $C_{\ell,\epsilon} M_{0,q}^{\epsilon}$ in either direction by Columns section 5. The multiplier $a_q^{-1/2}$ cancels the dilation, and $P_q^C$ endpoint costs are subpower. This uses the actual inverse on the two current coordinates. Combining with (10)–(12) gives the first inequality of (8) by taking $b$ sufficiently small for the requested $\eta$. Its constant can depend on $b$. Equation (5) with $p\eta\le\lambda$ gives the second inequality.

In particular each analytic ratio has **no zero** on $I$. A nontrivial analytic function with a real zero of order $m_0\ge1$ has logarithmic derivative $m_0/(\delta-\delta_0)+O(1)$ on a punctured side. This contradicts (7)–(8) also at an endpoint or at a simultaneous zero of $D_A$. Nontriviality follows from the two nontrivial vacuum limits. Thus $u_i^{[\ell]}$ is finite and absolutely continuous on $I$, with (7) holding almost everywhere. This is a statement about the analytic extension of the ratio. It does not exclude a simultaneous zero of the two separately compensated functions.


## 5. The negative part

For each fixed $\ell$ we have
$$
           E_i^{[\ell]}=\int_I (e_i^{[\ell]})^-\,d\delta\to0 ,
                     \qquad v^-=\max(0,-v).                         \tag{13}
$$
First the negative part tends to zero uniformly where $H_i\le H_*$ for any fixed $H_*$. Otherwise choose a sequence of such points in increasing periods with $e_i\le-\epsilon<0$. Take convergent subsequences for the displacements, the fitted histories at fixed levels, the unit current vectors and the fixed-period products. Here each selected box is itself a limit at that displacement. Its denominator has a real lower bound of type Vacuum (4) with a common loss $H_*+M+1$ beyond a depth onset depending on the box. Positive products then gives uniform compactness on all fixed lists, reflection positivity and continuous translations of the physical products. The estimates of Short distances and Flux use these uniform bounds and a common fixed schedule. The finite relations and conservation pass to the limit, which therefore satisfies Trace section 3 and Sign (2). In particular the unit current does not disappear. Equivalently take a single large interior $q$ in (11), now uniform since $H\le H_*$, and the two tests of section 4.

The values $\mathfrak m_i$ converge to the corresponding limit by the fixed shell defining them. For $a_i$ use the two-shell test on a mass with a separated second mass at some fixed sufficiently fine scale for the limit, where the translation derivative is nonzero. The two sides involve separated fixed profiles only. The denominator is nonzero for all sufficiently large members of the subsequence by convergence. Hence $a_i\to a>0$ and $-\mathfrak m_i/a_i\to-\mathfrak m/a\ge0$. This is the contradiction. On the omitted set $H_i>H_*$ the integral is at most $C_\ell e^{-\lambda H_*/2}$ by Cauchy–Schwarz, (5) and (8). Let $H_*$ increase. This proves (13).

## 6. An integrated volume step

Put $I'=[C_1,R_x/8]$, $\rho=3^{-4k'}$, $b_1=4(400/399)/B$. From (6), absolute continuity and $f_{i,\ell}(\delta)\in[\delta-C_1,\delta]\subset I$ for $\delta\in I'$,
$$
      0\le u_i^{[\ell]}(\delta)
          =\rho\,u_{i-k'}^{[\ell+1]}(f_{i,\ell}(\delta))
          \le \rho\big(u_{i-k'}^{[\ell+1]}(\delta)
                                      +b_1 E_{i-k'}^{[\ell+1]}\big).   \tag{14}
$$
In applying this again the argument of the upper bound stays at **the same** $\delta$. Write $U_i^{[\ell]}=\int_{I'} u_i^{[\ell]}$. For every fixed $m$ and $i\ge mk'$ this gives
$$
      U_i^{[0]}\le
          \rho^m U_{i-mk'}^{[m]}+
             |I'| b_1\sum_{j=1}^{m}\rho^j E_{i-jk'}^{[j]} .           \tag{15}
$$
Take $\limsup_{i\to\infty}$ first. Each term in the **finite** sum tends to zero by (13). The first term is bounded by $C\rho^m$ by (5). Letting $m\to\infty$ gives $U_i^{[0]}\to0$. Exactly the same conclusion holds from each fixed finite extension. The calculation avoids a conclusion about the theory on an infinite plateau of the first order.

In fact $\sup_{I'}u_i^{[0]}\to0$. From (7), (13),
$$
     u_i^{[0]}(t)\le u_i^{[0]}(y)+b_1 E_i^{[0]}
                        \qquad(C_1\le t\le y\le R_x/8).
$$
Integrating this over $y$ handles the interval through any fixed interior point. For the right endpoint use (8) with $p=2$, giving a common $1/2$-Hölder modulus for $u_i^{[0]}$ by (7). More directly, with $0<\epsilon<|I'|/2$, average on a one-sided interval of length $\epsilon$ about any given point. The bound is $U_i^{[0]}/\epsilon+C_0\sqrt\epsilon$, uniformly including the two endpoints. The integral of the positive part is controlled by
$$
 \frac{4(398/399)}B \int_{I'} (e_i^{[0]})^+
      \le u_i^{[0]}(R_x/8)-u_i^{[0]}(C_1)+b_1 E_i^{[0]}\to0 .
$$
Consequently
$$
       \sup_{I'} u_i^{[0]}+\int_{I'}|e_i^{[0]}|\,d\delta\to0 .         \tag{16}
$$
Interpolation with (8) also gives convergence of $e_i^{[0]}$ in every finite $L^p(I')$. This conclusion concerns an intensive logarithm. It gives no claim that $r_i$ itself tends to one.

## 7. Choosing actual couplings and periods

From any prescribed increasing list of period exponents choose a subsequence with $\sum_i\int_{I'}|e_i^{[0]}|<\infty$ by (16). Then $e_i^{[0]}(\delta)\to0$ for almost every $\delta$ on it. By Fatou and (5) the lower limit of $H_i^{[0]}$ along the same subsequence is finite almost everywhere. At any such point, excluding also the countable union of real zeros of the individual vacuum limits and the fitting exceptions of Flow, take increasing exponents realizing a common deficit bound. They may depend on $\delta$. The compactness and continuity of the two shell tests in section 5 give (1) for every further limit along them.

The argument uses only countably many normal-family selections and almost-everywhere conditions before the final period choice. Thus it may be applied to a specified countable list of models with the corresponding parameters affinely rescaled from a common unit interval, with successive finite diagonal choices as in Vacuum section 5. For a **finite list** one can also select periods of simultaneous bounded deficits by applying Fatou to the sum of their exponentials. For countably many use a positive summable weight on each model divided by one plus its integral bound in (5), and diagonalize the $L^1$ convergence in (16) on the first $j$ models at the $j$th choice. This gives bounds depending on each model. No comparison of fields in inequivalent groups is implicit.

[Finite checks](check_simple_energy.py) exercise the scale match, orientation of the derivative, logarithmic loss at a zero, and the integrated inequality with nonzero negative parts. They do not test the uniform analytic or reflection estimates.
