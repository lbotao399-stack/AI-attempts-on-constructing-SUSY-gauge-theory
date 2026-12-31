# What the short interval can miss on the actual four-sign torus

Use [cone (1)–(6)](cone.md) and [prediction (7)–(14)](prediction.md). We prove a lower bound on the **prediction statistic** on open sets in the support. It explicitly includes the continuum of short-time measurements, both full arrays and the wave. This differs from comparing two contracted signs. It tests whether the remaining integral could be removed by a pointwise estimate on the matrices alone.

## 1. Setup and claim

Use $m=n_0 d L^j$ sufficiently large at a fixed level, $M=L^{N-j}$ and $n=m M$. Take entire transverse planes at retained axial coordinates $0$ and $m/8$ with all colors and the opposite chiralities of (1). The physical centers differ by $d/8$. Increase $j$ so the collars leave $\Delta\ge d/16$. The side divisibility follows from the chosen $n_0$ and odd radix. Take $\tau_*$ in (5) smaller if necessary so $2J\tau_*<\alpha d/128$. Use $P>0$ in (6), with a sufficiently large fixed constant multiplying $\log(2+N)$.

For arbitrarily small **fixed** $\epsilon>0$ outside a countable exceptional set, put $\delta=\epsilon/d$. Let $w_\delta$ equal one up to $\delta$ and zero from $2\delta$ on, with values in $[0,1]$. It can also be the exact cut at $\delta$. Then for all sufficiently large $N$ there is an open set of positive joint vacuum probability on which
$$
 \boxed{\displaystyle
 \mathrm{Tr}\,\mathcal R(w_\delta)\ge c_{\epsilon,j,d}\, W_N,\qquad
 W_N=a Z_w/q.}                                                     \tag{15}
$$
In particular $\operatorname*{ess\,sup}h_N$ is bounded below away from zero. Thus (14) needs a measure estimate when $W_N$ grows. We do not assume growth or a limiting sign of the fitted wave logarithm. No claim about a divergent physical expectation follows from (15).

Use the flat histories of the earlier independent calculation, local commit **6e4632e832cf61a5eb32f50c07779ec0777b22ec**, file **independent_resonance/flat_cancellation.md**, blob **7f2c9a01dc188e46f8e4e67c6e6af938241a9891**. We give the needed proof here. At side $n$ choose constant commuting fundamental links
$$
 U_\mu=\exp(i\phi_\mu\sigma_3/(2n)),\qquad
 \phi_0=\pi-\epsilon,\quad \phi_1=\phi_2=\phi_3=\pi.
$$
At each smaller side down to $m$ use the same angles with that side. They are in the weak branches after choosing $m$ large. In raw tree gauge the commuting flat transports along lifts agree with the coarser replicas at crossings and the identity inside the cells. Hence there is no change by clipping and no repair. All plaquettes are identity. The conditional kernels have strictly positive density in neighborhoods of these arrays on the weak branch by [quartet §5](../quartet.md) and [density (3)](../../overlap_adjoint_20261205/overlap_mixed_density_dec25.md). At the microscopic level the adjoint AP operator is invertible for small $\epsilon>0$. The assigned arrays are in the support of the original probability law.

## 2. A full matrix at a distinct height

The forward adjoint charges are $0,\pm1$. In charge $+1$ choose AP mode $p$ with effective momentum $p+\phi/n=(k_l,0,0,0)$, $k_l=(2\pi l-\epsilon)/n$, taking $n$ consecutive integers $-n/2< l\le n/2$. Its partner is the negative AP momentum in charge $-1$. On this axial fiber the Wilson symbol is $-\cos k_l+i\gamma_0\sin k_l$, unitary. The half overlap gives
$$
 c_l=|\sin(k_l/2)|,\qquad K=-i\gamma_0\cot(k_l/2).
$$
The two charges have opposite cotangents. Distinct $l$ give different heights. Except for a countable set of $\epsilon$ over the sequence of cutoffs there are no other modes at those heights. Indeed every squared free height is real analytic in $\epsilon$ for all real angles by the flat gap. At $\epsilon=2\pi l$ only the given charge and its partner have zero height. Any transverse nonzero mode or the neutral AP color has positive height. Other axial labels are nonzero modulo $n$. No unintended equality is identically true.

The four probability boxes over all fine levels give the multiplier
$$
 r_M(k)^4,\qquad r_M(k)=\frac{\sin(Mk/2)}{M\sin(k/2)} ,
$$
since each of the four centered radix sums is uniform on the $M$ consecutive centered digits. The transverse effective factors equal one. Each normalized wave on a retained site has amplitude $m^{-2}\sqrt{Z_w/M}\,r_M(k_l)^4$ and phase $\exp(iM p\cdot X)$ by the endpoint transports. In counting norm on a full plane the amplitude per spin is therefore
$$
 d_l=\sqrt{Z_w/n}\,r_M(k_l)^4.
$$
In a charge basis use the adjoint of the real right row, moving the fixed spin $C^{-1}$ next to the gamma block. The axial mixed output at height $c_l$ is
$$
 A_{c_l}=d_l^2\cot(k_l/2)
 \big(-i e^{-i p_0(l)n/8}U_+ + i e^{i p_0(l)n/8}U_-\big).           \tag{16}
$$
Here $p_0(l)=k_l-\phi_0/n$ denotes the axial momentum, unrelated to the vacuum polynomial. The matrices $U_\pm$ have fixed nonzero norm independent of $l,N$, include the transverse normalized phase vectors, both spin entries of the unitary Weyl block of $\gamma_0 C^{-1}$ and the respective color projections. They are Hilbert–Schmidt orthogonal by color. The two phases are conjugates and differ from $\exp(\mp i k_l n/8)$ by constants independent of $l$.

## 3. A trial array in the exact ellipsoid

Take a smooth real even nonnegative bump $f$ supported in $(-1/64,1/64)$ with positive integral. Use centered representatives of $\mathbb Z/n$ and the real coefficients
$$
 \alpha_l=\frac1n\sum_r f(r/n)e^{-ik_l r},\qquad
 \sum_l\alpha_l e^{ik_l r}=f(r/n)
$$
on that interval of representatives. Outside it use quasiperiodic extension. For each $B$, $|\alpha_l|\le C_B(1+|l|)^{-B}$ by summing finite differences on the compactly supported sequence and $n|\sin(k_l/2)|\ge c|l|$ for nonzero $l$. Also $\alpha_0$ stays bounded below by a positive constant by Riemann sums. For fixed $\epsilon$,
$$
 |r_M(k_l)|\ge c_{\epsilon,m}/(1+|l|).
$$
The numerator has a strictly positive minimum in modulus over the $m$ residues, and the denominator costs at most $C_m(1+|l|)$.

For use **only as a trial vector** in (9) put
$$
 v_{c_l}=b_{c_l}\,\alpha_l\,
         {\rm vec}(A_{c_l})/(d_l^2\cot(k_l/2)),
 \qquad v_c=0\quad\hbox{otherwise}.                               \tag{17}
$$
No change is made to the actual propagator. For each $l$ both charges and both spins have the common amplitude $d_l$ on each end. Thus (8) applied to these scalar multiples gives
$$
 \sum v_c^\dagger D_c^\# v_c
       \le C q\sum_l|\alpha_l|^2/d_l^2
       \le C_{\epsilon,j,d}/W_N .                                  \tag{18}
$$
Here $n=d/a$. The cotangent cancels before estimation, including at modes close to height one. It is never zero with these angles.

To estimate the observations in (9), remove $b$ momentarily from (17). In the two charge channels (16) reduces the sums with multiplier $\cos(t x_{c_l})$ to fixed multiples of
$$
 \sum_l\alpha_l e^{\pm i k_l n/8}
        \cos\left((t/a)\sin(k_l/2)\right).
$$
This is the value at $\pm n/8$ of the scalar wave acting on the sampled $f$. The signed momentum basis here is the quasiperiodic one, and the squared symbol is $(2-S-S^\dagger)/4$ for its unitary shift $S$. In the exponentially weighted Schur norm, the power series of the cosine costs at most $\exp(J|t|/a)$ after increasing $J$ in (5) to bound the square root of that weighted norm. The support of $f$ is at distance at least $7n/64$ from the evaluation sites. Hence the sums are exponentially small in $1/a$ on $|t|\le 2\tau_*$. This is a discrete propagation estimate and uses no continuum dispersion approximation.

Restore $b$ by its cosine-measure approximation $g_R$ of §3 of [cone](cone.md). The error is $O(e^{-cR})$ since $\sum|\alpha_l|$ is bounded. The product formula costs $O(R)$ on the exponential estimate. Thus $\|Uv\|+ \sup_{|t|\le\tau_*}\|V(t)v\|\le C(e^{-cR}+R e^{-\gamma'/a})$. Choose the constant in $R$ so that $l_N^P e^{-cR}\sqrt{W_N}\le1$ for $l_N=2+N$, as allowed in (6). By (18) this proves $v^\dagger J v\le C/W_N$.

For the low mask only $l=0$ contributes to (17) after delay. Its height is below $a\delta$ and the next axial height exceeds $2a\delta$. Thus $\|Wv\|\ge c_{\epsilon,j,d}$ by (16). Apply the ellipsoid bound of (10) with $v^\dagger J v$ in place of $\xi$ to prove (15) at the specified flat history.

For the open-set assertion keep the finitely many axial height groups separated by circles at each fixed cutoff. Assign the same scalar $\alpha_l/(d_l^2\cot(k_l/2))$ to **all** heights into which the corresponding group splits, always multiplying the actual $b_c\,{\rm vec}(A_c)$ at that draw. The low mask is constant on the relevant groups if the jump avoids them, or use its continuous version. The output and the observation norms are continuous by continuous functional calculus inside each fixed circle, uniformly for time in the compact interval. The upper bound from (8) for the energy remains continuous using the **whole group** in the bound and $|b_c|\le1$. A vanishing $b_c$ can always be omitted. At the flat center that upper bound is precisely the estimate used in (18). Thus the two bounds persist with enlarged constants on some neighborhood even if the ranks of the output projections change. Positive joint probability follows from §1. No cutoff-uniform size for this neighborhood is needed or proved.

## 4. Equal scalar information and different actual atoms

There is also a test on the true propagator itself. Use the transverse sum on each plane, normalized by $m^{-3/2}$, with actual level-$j$ transports to a common root in fixed coordinate order. Keep only the two charged colors using $(1-{\rm Ad}\,U_\perp)/2$ with a transverse winding loop, and take their half trace. Fix a spin entry normalized to read $\gamma_0 C^{-1}$ as one. Denote the axial displacement fraction by $r=1/8$ or $1/4$. All these choices are bounded at fixed level. On the flat draw the transports restore the effective momentum in the plane phases. The transverse sum kills nonprincipal aliases by the zeros of $r_M$. Per charge the axial full sum is
$$
 \frac{Z_w}{n}\sum_{z^n=\omega} z^{-nr} r_M(k)^8\,\frac{z+1}{z-1}
         =\frac{2 Z_w}{\omega-1},\qquad z=e^{ik},\quad
 \omega=e^{\mp i\epsilon}.
$$
Indeed $(z+1)/(z-1)=1+2\sum_{h=0}^{n-1}z^h/(\omega-1)$. The Laurent weights in $r_M^8$ sum to one with exponents of modulus at most $4(M-1)$. Each selects exactly the interior exponent $h=nr-\text{exponent}$ in the shifted root sum. The full half trace is $-Z_w$ for **either** displacement. At each cutoff the two tests have the same scalar vacuum and mass tags, all individual projected row lengths at every height, the same unfiltered contracted matrix and the same short-time reading up to (5). Yet the lowest half trace is exactly
$$
 -\frac{Z_w}{n}\cot(\epsilon/(2n))r_M(\epsilon/n)^8\sin(r\epsilon).
                                                                    \tag{19}
$$
The phase of the joint mark matters. Here the winding test is on a fixed torus, with no interpretation as a compact nonwinding four-space test.

For the atom comparison report the profile **in units of the actual common $Z_w$**. At fixed $\epsilon$ and in the cutoff limit the lowest height stays at positive $x=\epsilon/(2d)$. Taking $\epsilon_N\downarrow0$ instead along the chosen flat configurations, the lowest term divided by $Z_w$ tends to $-2r$ at $x=0$, different for the two tests. All remaining modes have $x$ bounded away from zero and the coefficient tails in these units are summable uniformly, since for $l\ne0$ the absolute weights are at most $C_m(1+|l|)^{-9}$ by the sine denominator bound and the cotangent. The fixed-$l$ coefficients have limits by the explicit formulas, so these are genuine finite signed measure limits of the **conditional profiles per wave**. Shrinking the cut before taking $N$ to infinity gives zero for every positive $\epsilon_N$ at that cutoff. At $\epsilon=0$ itself there are eight zero coordinates, the two-slot undivided value is zero and the kernel top must be retained. Approaching it on the flat family the vacuum has the factor $c_0^4$ of the two charged quartets. The original coefficients carry this factor and the wave in (19). This calculation neither divides the physical law by $Z_w$ nor establishes any surviving integrated atom.
