# The vacuum finite part and the higher logarithmic Ward coefficients

Wilson–Majorana B08, [Issue 107][issue], input [73ee5c37][input]. Human operator Li Botao. Calculation by OpenAI Codex. The November massive-QCD calibration transports the original vacuum times its physical marker. The chiral SU(5) marked reading divides by that same vacuum integral. Here the vacuum is the signed one-gluino partition on the original Wilson links, with the antiperiodic time seam. [Massive calibration][qcd] · [Chiral reading][su5]

## The constant in the original vacuum

Set $\lambda=4/g^2$ as in the [fixed-period expansion][log]. After extracting the common Laplace power $\lambda^{-(9N^4-3)/2}$, the vacuum equals $A_N\log\lambda+B_N+O_N(\lambda^{-1/2}\log\lambda)$, where $A_N>0$. The [angular density][angular] of the central toron action $Q$ on $S^{11}$ is $\mathfrak l f(q)\,dq$ at $q=Q$. The angular Laplace integral is $\mathfrak a(\tau)$. Equation (2) of that source gives
$$
 f''(dq)=\frac{1+\mathbf 1_{q>1/4}}{\sqrt{1-3q}}\,
 \mathbf 1_{0<q<1/3}\,dq-\delta_{1/4}(dq).
$$
The point mass is the jump $-2/3-1/3=-1$ of $f'$ at $1/4$. Both $f$ and $f'$ vanish at the outer endpoints. Two integrations by parts give
$$
 \frac1{\mathfrak l}\int_0^T\tau^2\mathfrak a(\tau)\,d\tau
 =\int_0^{1/3}\frac{1-e^{-Tq}}q\,f''(dq).
$$
Subtract $\int_0^{1/4}(1-e^{-Tq})\,dq/q$. The remaining two continuous masses at $T=\infty$ are $2\log(4/3)$ and $2\log3$, by $u=\sqrt{1-3q}$. The atom contributes $-4$. The subtracted integral minus $\log(T/4)$ tends to Euler's constant $\gamma$. In fact
$$
 \left|\frac1{\mathfrak l}\int_0^T\tau^2\mathfrak a(\tau)\,d\tau
     -\log T-(\gamma+\log4-4)\right|
 \le \frac4T+\left(\frac4T+2\log3+4\right)e^{-T/4}.
$$
On $[0,1/4]$ the remaining density is $3/[\sqrt{1-3q}(1+\sqrt{1-3q})]\le4$. The other continuous mass costs $2\log3\,e^{-T/4}$ and the exponential-integral tail costs at most $4e^{-T/4}/T$.

For a central quaternion radius $\epsilon$, the radial upper endpoint is $T=2N^4\lambda\epsilon^4$. On the flat stratum the adjoint angle has length $|\theta|=2N\epsilon(1+O_N(\epsilon^2))$ on this boundary. The exterior integral's singular part contributes $-4\log(2N\epsilon)$, with boundary error $O_N(\epsilon^2)$. Combining it with $\log(2N^4\epsilon^4)$ gives $-\log8$ at every $N$. With $W_N$ the [flat gauge density][flat] and $P_N(\theta,m)$ the oriented flat Pfaffian at bare mass $m$, the vacuum finite part is exactly
$$
 \frac{B_N}{A_N}=\gamma-4-\log2+
 \frac4{|S^3|}\int_{[-\pi,\pi]^4}
 \left[ W_N(\theta)\frac{P_N(\theta,m)}{P_N(0,m)}
          -\frac{\mathbf 1_{|\theta|<1}}{|\theta|^4}\right]d^4\theta .
 \tag{1}
$$
Indeed the leading flat density in the source's central normal coordinates is $4\,dr/(r|S^3|)$ times angular measure in units of $A_N$. The smooth changes in its central prefactors have remaining integrated cost $O_N(\epsilon)$ in the limit at fixed $\epsilon$. The exterior and central terms then match as $\epsilon\downarrow0$. At $m=\mu/N^4$ the twist density tends to (3) of [the critical-window calculation][critical]. Near zero the subtracted radial density is bounded in absolute value by $C_M(1+|\log r|)\,dr$ for $|\mu|\le M$, by (6) of [the flat calculation][flat]. Away from zero the density is bounded and converges along every such mass sequence. Thus (1) has a common limit uniformly on that window.

## The complete spin reading in the denominator

Use the canonical two-vectors $C,S,T$ of [the critical-window calculation][critical]. Write $X^0$ for the leading value and $b_X$ for the first inverse-logarithmic coefficient of any of these **vacuum-normalized** rows. At fixed $N$ its corresponding undivided row, after extracting the common Laplace power, $A_N$, and the prescribed coupling and period factors, is
$$
 X^0(\log\lambda+B_N/A_N)+b_X+O_N(\lambda^{-1/2}\log\lambda).
 \tag{2}
$$
The fixed-period [normal and toron expansion][fractional] gives the power remainder. More explicitly, in the central chart put $\tau=2N^4\lambda r^4$. In the vacuum and ordinary source terms, averaging over opposite angular points makes the smooth prefactor minus its central value $O_N(r^2)$ with all the fixed angular derivatives used in Gaussian expansion. In the toron insertion extract $\lambda r^4$ first. Its angular prefactor and its first normal derivative vanish on the rank-one stratum because the original source contains two clovers. At $\tau\ge1$ the normal Gaussian expansion of this difference, after its leading term is removed and the common $\tau^{-3}$ extracted, has error $O_N(r^2/\tau)$ for both types of insertion. For $\tau\le1$ the difference from its leading exterior coefficient costs $O_N(r^2)$ in the same radial integral against $dr/r$. Integrating the two bounds at $r=(2N^4\lambda)^{-1/4}$ costs $O_N(\lambda^{-1/2})$. The ordinary normal-coordinate errors bounded by $C_N(\sqrt Q+\lambda^{-1/2})$ in [the source proof][log] cost $O_N(\lambda^{-1/2}\log\lambda)$. The constant toron insertion gives the original harmonic term $-c_O^{\rm h}/3$. The same estimates apply to each of the six physical rows before forming determinants.

The compact Ward mass is $-N^{-1}\det(S,T)/\det(C,T)$. To extract its inverse-logarithmic coefficients one may insert (2) into both determinants and discard the power remainder at fixed $N$. Take $m=\mu/N^4$ and divide each affine row by $\log\lambda$ before passing to large $N$. The boundedness of the leading and first-order scaled rows, (1), and the uniform ordered determinant floor keep the resulting denominator away from zero on a fixed complex disc about $1/\log\lambda=0$. At this mass the components $C_1,T_2,S_2$ and their $b$ coefficients are $O_M(N^{-3})$, while $S_1^0,b_{S,1}\to0$. Consequently $N^3S_1T_2\to0$, $C_1T_2\to0$, and $T_1$ cancels uniformly on a smaller disc. These are bounds on the affine rows divided by $\log\lambda$. The remaining denominator is the affine full-spin row $C_2$.

For spatial integer momentum $n$ let $R$ be the thermal reading (4) of [the critical-window calculation][critical] at $x=2\pi n+\theta_s$, $t=\theta_0$. Its neutral norm $\mathcal N$ includes the separate zero-spatial reading $3/2$. In the full spin projection the two harmonic changes $(V_\sigma-V_{-\sigma})/9$ cancel. One neutral color gives $1/3$ of the ordered row, and the two charged colors give $2\sum_{n\in\mathbb Z^3\,\mathrm{momenta}}R/(3\mathcal N)$. Using the limiting density (3) of that source gives
$$
 \lim_{N\to\infty,\,3\mid N}\left(\frac{B_N}{A_N}+
      \frac{b_{C,2}}{C_2^0}\right)
 =\gamma-4-\log2+\frac4{|S^3|}\int_{[-\pi,\pi]^4}
 \left\{\left[\frac{\prod_{n\in\mathbb Z^3\,\mathrm{momenta}}H}
 {4\prod_{n\ne0\,\mathrm{neutral\ momenta}}H(2\pi n,0)}\right]^2
 \left(\frac13+\frac{2}{3\mathcal N}\sum_{n\in\mathbb Z^3\,\mathrm{momenta}} R\right)
 -\frac{\mathbf1_{|\theta|<1}}{|\theta|^4}\right\}d^4\theta .
 \tag{3}
$$
Here $H=(\cosh |x|+\cos t)/(\cosh |x|-\cos t)$. Pair the four assignments of time before removing the central ball. The charged central reading tends directionally to $2(1-\theta_0^2/|\theta|^2)$, whose paired mean is $3/2$. This cancels the leading pole after subtracting the unit-ball term. At the antiperiodic resonance $H^2R$ has its continuous, cleared value. The same radial modulus and the summable large-momentum bounds give convergence uniformly for bounded $\mu$.

The limiting ratio of the two affine full-spin rows is determined by its value at $1/\log\lambda=0$, its first derivative there, and its denominator. The ordered value of $N^4\mathfrak m_N$ tends to $\mu+\beta_\chi$, where $\beta_\chi$ is the [ordered critical shift][root]. The first derivative tends to the [certified limit of $N^4\ell_N$][integral]. Hence for every $j\ge1$, the coefficient of $(\log\lambda)^{-j}$ in the fixed-period $N^4\mathfrak m_N(\mu/N^4,g)$ tends to
$$
 \left(\lim_{N\to\infty,\,3\mid N}N^4\ell_N(\mu/N^4)\right)
 \left[-\lim_{N\to\infty,\,3\mid N}
       \left(\frac{B_N}{A_N}+\frac{b_{C,2}}{C_2^0}\right)\right]^{j-1}.
 \tag{4}
$$
The convergence is uniform for bounded $\mu$ at each $j$, by Cauchy's formula on the disc above. One can recover the derivative of the limiting affine numerator directly from the finite-period derivative of the ratio and the converging affine denominator. Terms dropped from the determinant and their derivatives tend to zero on smaller discs. This avoids interchanging the actual cutoff-dependent power remainder with a coupling limit.

## Directed enclosure on the full twist cube

Use the same radial sectors, fully paired time assignments, Bernstein ellipses, cleared resonance and nonzero-mode estimates as in [the first-coefficient proof][integral]. In one sector write $\theta=sv$, $s=\pi z$, $v=(1,u_1,u_2,u_3)$ and $A=1+u_1^2+u_2^2+u_3^2$, for $z,u_i\in[0,1]$. Subtract $1/(s^4A^2)$ over the entire cube and restore the portion outside the spherical unit ball exactly. Integrating $ds/s$ from $1/\sqrt A$ to $\pi$ gives the restoring integrand
$$
 \frac{128}{\pi^2 A^2}\log(\pi\sqrt A)
$$
after summing the four time assignments. For the remaining difference the total Jacobian is $128s^3/\pi$. Each time assignment in the [interval evaluator](ward_vacuum.cpp) carries one quarter of these factors.

On the one-parameter ellipse, $\Re A\ge55/64$ and $|A|<5$, so $|\log(\pi\sqrt A)|<3$ on the principal branch. For $|s|\ge1/2$ the nonzero-mode absolute sum of $R$ is bounded by
$$
 26\cdot180\cdot18\,e^{2(5.6)/3}
    \sum_{k\ge1\,\mathrm{momentum\ shells}}k^3/50^k<83000 .
$$
Combine it with the cleared central bound for $H^2 R$, the $e^{19}$ bound for the nonzero-mode product, the central denominator $16$, and $\mathcal N\ge3/2$. The [interval check](verify_ellipse.py) gives a modulus bound $2\cdot10^{29}$ for each complete paired integrand including both subtraction terms. For $|s|\le1/2$, the vacuum has unit pole coefficient relative to $1/(s^4A^2)$. The marked row has relative coefficient $1+(1-4v_t^2/A)/(3\mathcal N)$. The latter averages to one, also at complex $v$, by summing $v_t^2$ over all four time assignments. The only possible simple pole after the radial Jacobian is therefore removable. The maximum modulus principle supplies the same bound on the small disk. Each order-64 tensor Gauss integral has absolute quadrature error at most $64\cdot10^{29}/2^{128}$.

On real nodes the omitted unweighted shell has $R\le5q e^{-2q/3}$, $(2k-1)\pi\le q<12k$. The positive omitted tail is at most $26\cdot5\cdot12\cdot9\sum_{k>K\,\mathrm{momentum\ shells}} k^3/50^k$ at momentum cutoff $K$. The product uses the original two-sided winding tail. The angular logarithm uses $u=(\pi\sqrt A-4)/(\pi\sqrt A+4)$ on real nodes. Here $|u|<1/4$, and the odd Taylor sum for $2\operatorname{atanh}u$ through degree 31 has absolute remainder below $2^{-64}$. The computation uses binary64 outward intervals, the certified adjacent bounds on $\log4$, and exact dyadic summation of the shard endpoints. For Euler's constant the checker encloses $\gamma$ between $H_n-\log n-1/(2n)$ and $H_n-\log n-1/[2(n+1)]$ at $n=16384$, with $H_n$ the harmonic sum. Indeed $H_n-\log n-\gamma$ sums the integrals of $(x-k)/x^2$ on $[k,k+1]$ for integers $k\ge n$. Each is above $1/[2(k+1)^2]$ and below half the integral of $x^{-2}$, since the two factors $x-k$ and $x^{-2}$ are oppositely ordered on that interval.

The 64 radial shards give 11,714,560 time-sector evaluations for each of the two integrals. Including both tails and the central constant gives
$$
 \begin{aligned}
 18.5436269&<\lim B_N/A_N<18.5436271,\\
 17.7590987&<\lim\big(B_N/A_N+b_{C,2}/C_2^0\big)<17.7590990 .
 \end{aligned}
$$
The second coefficient of the $N^4$-scaled measured mass lies in $(-7103.2994,-7103.2990)$ in the ordered cutoff limit. All subsequent coefficients in (4) alternate strictly. The [first fractional term](compact_ward_fractional_bound.md) now has a cutoff-uniform bound on this window. Higher coupling powers at $g^2=K/\log N$ remain open.

[Slurm shards and source hashes](vacuum_ward_certificate.json) · [Exact interval aggregation](check_vacuum_ward_certificate.py). Run `python3 -IB verify_ellipse.py`, `python3 -IB check_limiting_ward_center.py` and `python3 -IB check_vacuum_ward_certificate.py`. For full reproduction generate the order-64 nodes with `gauss_nodes.py 64`, compile `c++ -O3 -std=c++17 -fno-fast-math -ffp-contract=off ward_vacuum.cpp -o ward_vacuum`, then run `./ward_vacuum gauss64.txt 64 8 i 64` for each integer shard `i` from 0 through 63. Distinct internal OpenAI Codex reviewers `scope_review` and `transfer_review` derived the toron constant independently. The former checked the paired cubature against an uncompressed tensor rule. The latter checked the affine reduction, the neutral reading and the cancellation of the mixing-current row.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/73ee5c377c1e5c3af1f02da84b87ff4b3901498e
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L153-L168
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
[log]: ../../stage45_ordered_physical_ward_20261128/fixed_period_compact_ward_log.md
[flat]: ../../stage45_ordered_physical_ward_20261128/flat_holonomy_finite_part.md
[angular]: ../../stage45_ordered_physical_ward_20261128/compact_toron_fractional_term.md
[fractional]: ../../stage45_ordered_physical_ward_20261128/compact_toron_ward_first_fractional.md
[root]: ../../stage45_ordered_physical_ward_20261128/ordered_ward_next_coefficient.md
[critical]: critical_holonomy_response_limit.md
[integral]: limiting_ward_integral.md
