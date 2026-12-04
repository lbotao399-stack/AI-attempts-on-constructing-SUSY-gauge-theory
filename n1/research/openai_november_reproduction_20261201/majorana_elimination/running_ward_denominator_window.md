# A necessary bare-mass window for the running Ward denominator

Wilson–Majorana B08, [issue 107](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107). Keep the signed vacuum, the temporal antiperiodic seam and the full physical marks at separation $N/3$, with $3\mid N$. The November [QCD calibration](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L158-L171) and [chiral normalized mark](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77) use a common history for calibration. Here $\delta=c_1\tau_2-c_2\tau_1$ is the determinant of the two vacuum-normalized full-spectator rows. The two factors in each product are independently integrated.

At $g^2=K/\log N$ with fixed $K>0$, suppose $N^9|\delta|/g^4\ge a>0$ along a sequence with $|m|\le1/2592$. Use $u=g^2/146279772979200$ from the [signed minor estimate][good], $[x]_+=\max(x,0)$, and the [transfer constant][flux] $D=\log[9^6 e^{18}(1-1/2592)^{-6}]$. Then
$$
\limsup_{N\to\infty}
 \left(N[m+u]_+-\frac{33}{2}\log N+3\log\log N\right)
 \le 3\log\frac{32(D+9\log2)}{33\sqrt a}.
\tag{1}
$$
The coefficient of $\log N$ and the explicit correction apply to the canonically scaled denominator on all admitted periods. The hypothesis is a lower bound on that denominator.

## From absolute plaquette energy to both physical spin traces

For $V=N^4$, $\beta=4/g^2$, write $E=\sum_{p\;\mathrm{plaquettes}}(1-\operatorname{tr}_{\mathbf 2}U_p/2)$. The [thermal transfer comparison][flux] gives $Z_{\rm abs}(\beta)\ge Z_m(\beta)\ge[e^{-18}(1-1/2592)^6]^V Z_{\rm g}(\beta)$ and $Z_{\rm abs}(\beta/2)\le9^{6V} Z_{\rm g}(\beta/2)$. The pure one-link multiplier comparison with dilation two, applied to the six orientations, gives $Z_{\rm g}(\beta/2)\le2^{9V}Z_{\rm g}(\beta)$. Jensen's inequality in the absolute Pfaffian law therefore yields, uniformly on the entire mass cap,
$$
 \frac{\beta}{2V}\mathbb E_{\rm abs} E
 \le \frac1V\log\frac{Z_{\rm abs}(\beta/2)}{Z_{\rm abs}(\beta)}
 \le D+9\log2 .
\tag{2}
$$

The original four-leaf clover has $\|F_{ij}\|^2\le2\sum_{p\in\mathrm{clover}_{ij}}(1-\operatorname{tr}_{\mathbf2}U_p/2)$ by Cauchy–Schwarz on the four quaternion vectors. Thus the sum of its squares over all sites and planes is at most $8E$. For the full source matrix $h^\chi$ from color-spin to spin, the Clifford trace of two distinct plane matrices vanishes and each plane matrix has squared Hilbert–Schmidt norm four. Hence
$$
 \|h^\chi\|_{\rm HS}^2=4\sum_{i<j\;\mathrm{clover\ planes}}\|F_{ij}\|^2 .
$$
Right multiplication on the spin slots by $\gamma_0$ gives the same value for $S_0$. The electric and magnetic sources and $T_0$ take their respective subsums. The same formulas hold after concatenating source matrices over a time slice. Each matrix has a fixed Clifford parity, so $\operatorname{tr}(\gamma_0 h h^\dagger)=0$ by conjugation with $\gamma_5$. For any complex $\lambda_1,\lambda_2$ of squared moduli summing to one, insertion of $\lambda_1 I+\lambda_2\gamma_0$ on the spin output thus preserves its Hilbert–Schmidt norm. The charge matrices in the two original traces are unitary.

Let $b=m+u>0$, $d=N/3-1$, $\eta=N^4\exp[-1/(1016064 u^2)]$. Under the [original finite conditions][channel] $N>2\lceil u^{-1/2}\rceil+2$, $\eta\le1/4$, let $L_d$ bound the full inverse block between the two time slices on the good event $\operatorname{Re}D_W(m)>bI$. The source average divides the slice pairing by $N^3$. Using the Hilbert–Schmidt inequality, Cauchy–Schwarz in the absolute law, and time translation, the good part of every unit linear combination of the two spin traces is bounded in absolute-vacuum units by $32 L_d\,\mathbb E_{\rm abs}E/V$. The full source and both currents obey this same estimate. The two coefficients of a centered time difference have absolute sum one. The bad part in each individual trace is bounded by $6912\,\eta N^{3/2}L_d/(1-\eta)$ by the original coordinate-minor estimate: the source's $13824$ includes its particular block factor $2/b$. The bound survives kernel saturation because the comparison is made on each undivided minor before summing. A unit linear combination costs at most $\sqrt2$ on the bad part. Division by the signed partition gives, for both full coefficient columns and also the supercurrent column,
$$
 \|(c_1,c_2)\|_2,\ \|(\tau_1,\tau_2)\|_2,\ \|(s_1,s_2)\|_2
 \le
 \frac{16(D+9\log2)g^2+6912\sqrt2\,\eta N^{3/2}/(1-\eta)}
      {1-2\eta}\,L_d .
\tag{3}
$$
This holds for the electric and magnetic spectators as well.

## Proper-time estimate and inversion of the determinant bound

Conjugate $D_W(m)$ by multiplication with $e^{\theta\,{\rm dist}(x_0,0)}$, using periodic time distance. Each temporal hop has a unitary transport, including the seam sign, and its own $\gamma_0$ projector. The two projectors have orthogonal domains and ranges. The norm of the conjugation error is at most $e^\theta-1$, as in the [projector tilt calculation][tilt]. Thus at proper time $s>0$ the separated block of $\exp[-sD_W(m)]$ has norm at most
$$
 \exp[-bs-d\theta+s(e^\theta-1)] .
$$
This follows by differentiating the squared norm of a vector evolved by the conjugated operator. For $s<d$ choose $\theta=\log(d/s)$. For $s\ge d$ take zero. Integrating the semigroup gives an admissible finite bound
$$
 L_d=\frac{e^d d!}{d^d(1+b)^{d+1}}+\frac{e^{-bd}}b .
\tag{4}
$$
The first term extends $\int_0^d (es/d)^d e^{-(1+b)s}\,ds$ to infinity. Concavity of $\log$ and the trapezoid inequality on $[1,d]$ give $d!e^d/d^d\le e\sqrt d$. The ratio of the first term in (4) to its second is bounded by $e b\sqrt d\,\exp(db^2/2)$, using $b-\log(1+b)\le b^2/2$. It tends uniformly to zero when $0<b\le C\log N/N$ for fixed $C$.

Both terms of (4) decrease with $b$. To prove (1), evaluate (3) at the comparison value
$$
 Nb=\frac{33}{2}\log N-3\log\log N+c
$$
for fixed real $c$. Then $N^{9/2}L_d\to (2/33)e^{-c/3}$. At the prescribed coupling $\eta N^{3/2}/g^2\to0$. By the determinant inequality for the two Euclidean column norms, the limsup of $N^9|\delta|/g^4$ on masses at or above the comparison value is at most
$$
 \left[\frac{32(D+9\log2)}{33}e^{-c/3}\right]^2 .
$$
Any $c$ above the right side of (1) makes this smaller than $a$. The case $b\le0$ satisfies (1) directly.

## Upper endpoint of the six-trace weak-coupling interval

With $|N^4m|\le840$, choose
$$
 Nu=\frac{51}{2}\log N+\frac32\log\log N+c
\tag{5}
$$
for fixed $c$. The six-trace optimum from the [fixed-period calculation](ordered_electric_holdout.md#the-exact-minimum-for-all-six-physical-traces) satisfies
$$
 \limsup_{N\to\infty}\frac{N^8}{g^2}
 \inf_{A,\mathfrak m}\max_{i,X}|r_{Xi}|
 \le \frac{16e\sqrt{51}}3(D+9\log2)e^{-c/3}
\tag{6}
$$
uniformly on the displayed mass range. At $c=2$ the right side lies between $1989.29$ and $1989.30$, strictly below $2125$. Replacing $c$ by a sequence tending to infinity and of order $o(\log N)$ gives limit zero. Here $i$ ranges over both traces and $X$ over the full, electric and magnetic spectators.

For (6) retain the temporal kinetic form $K_{\rm time}=I-(T+T^\dagger)/2$ of the spin-signed unitary time shift $T$. Take $e^\theta=1+b-3/N$. Give the inequality $\operatorname{Re}D_W(m)\ge K_{\rm time}+mI$ weight $3/(2Nu)$ and give the good-event bound the remaining weight. Subtracting the tilt error gives
$$
 \operatorname{Re}D_f\ge\frac{3}{2N}(I+K_{\rm time}/u)
$$
for the tilted matrix $D_f$. Both weights are admissible eventually under (5). For $G=\operatorname{Re}D_f$, the middle factor in $D_f=G^{1/2}(I+iG^{-1/2}\operatorname{Im}D_f\,G^{-1/2})G^{1/2}$ has inverse norm at most one. Compress the two outer factors to their individual time slices. If $\cosh\xi=1+u$, the diagonal temporal resolvent with holonomy phase $\phi$ equals
$$
 \frac{1}{N}\sum_{\substack{0\le j<N\\\mathrm{temporal\ modes}}}
 \frac{1}{u+1-\cos((2\pi j+\phi)/N)}
 =\frac{1}{\sqrt{u(2+u)}}\frac{1-e^{-2N\xi}}{1-2e^{-N\xi}\cos\phi+e^{-2N\xi}} .
$$
Indeed the Fourier coefficients of $(\cosh\xi-\cos t)^{-1}$ are $e^{-|k|\xi}/\sinh\xi$ and the grid retains multiples of $N$. Taking the largest phase factor and undoing the tilt yields the second admissible block bound
$$
 L_d=\frac{2N}{3}\sqrt{\frac{u}{2+u}}\,
       \coth(N\xi/2)\,(1+b-3/N)^{-d}.
$$
Now $N\xi\to\infty$, $d\log(1+b-3/N)=(Nu-3)/3+o(1)$ uniformly, and $N^8\sqrt{N(Nu)}e^{-Nu/3}\to\sqrt{51/2}\,e^{-c/3}$. Substitution into (3) with both trial coefficients zero proves (6). This bounds the interval starting at zero in which the fixed-period lower bound survives. The location of a regular zero of the full Ward mass at fixed $K$ remains open.

Human operator Li Botao. OpenAI Codex, input 81ec01c4. Internal OpenAI Codex reviewer transfer_review checked the proper-time bound, the absolute-minor transfer, the two-trace estimate and both limiting coefficients.

[flux]: ../../wilson_signed_electric_flux/README.md#2-removing-the-marked-plaquettes
[good]: ../../wilson_compact_ward_root/README.md#4-a-simultaneous-bound-at-the-signed-mass-boundary
[tilt]: ../../wilson_compact_ward_root/ward_review.md#energy-and-single-slice-estimates-at-the-crossover
[channel]: ../../stage41_ward_20261124/mass/ordered_limit_separation.md#1-an-explicit-prefactor-in-pr81s-complete-channel-bound
