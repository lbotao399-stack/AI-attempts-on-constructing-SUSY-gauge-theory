# A uniform two-sided Wilson trial

Let $N\ge20$ be even, $M=N^2$, $\theta=2\pi/M\in(0,2/125]$, $q=e^{-i\theta}$. Use zero holonomy and the charge column $(0,0)$ for any of the three pairings in MatchingLines.lean. Keep the four AP seams. This verifies the trial inequality of ScaleTests.lean by a finite mathematical argument with uniform constants.

## Ordered magnetic planes

The source files in actual_odd_cartan_witness are MagneticLift.lean for the signed lift, CartanPhase.lean for the half-angle, CartanColor.lean for the character $e^{-2is}$, and MagneticShift.lean and MagneticCycle.lean for the shifts and AP cycles. The pair order is $(0,1),(2,3)$ for the direct label, $(2,0),(1,3)$ for the crossing, and $(0,3),(1,2)$ for the outside pairing. Since $M_{02}=-1$ for the crossing, reversing that pair gives the same positive commutator orientation as the other planes. Reorder the Clifford matrices with the shifts. This preserves the Wilson sum and grading.

The shifts $U,V$ act on the $N^2$ scalar sites of their plane. They are unitary and $UV=qVU$. Each $N$th power is diagonal, consisting of a minus sign from its AP seam times an $N$th root of unity from the signed cycle at zero offset. Hence $U^M=V^M=I$ by evenness. Since $q$ is primitive, the $V$-orbit of a unit $U$-eigenvector cycles through all $M$ distinct eigenvalues. Start at eigenvalue 1 and use this orthonormal orbit as a complex linear basis, giving
$$
 Ue_n=q^n e_n,\qquad Ve_n=e_{n+1\bmod M}.
$$
This is the argument of PlaneWeyl.lean. The two planes act on separate tensor factors since the half-angles involve only their own coordinates. The scalar space has dimension $M^2=N^4$.

## A uniform bound on the one-plane ground energy

Write $C_1=(U+U^\dagger)/2$, $S_1=(U-U^\dagger)/(2i)$, and similarly $C_2,S_2$ using $V$. Put $L_j=I-C_j$, $L=L_1+L_2$. For the least eigenvalue $\mu$ of $L$ we prove
$$
 0\le\mu\le\theta/2-\theta^2/64.
$$
The lower bound follows from $2L_j=(I-T_j)^\dagger(I-T_j)$. For the upper bound put $a=1+\theta/6$, $y=a\theta/2$, $\rho=e^{-y}$. Use the positive comparison vector
$$
 f_n=e^{-a\theta n^2/2},\qquad -M/2\le n<M/2,
$$
where the interval specifies the centered representative. At $n=-M/2$ the wrapped lower neighbor has absolute index $M/2-1$ instead of $M/2+1$, increasing the neighbor value. The other wrap replaces $M/2$ by $-M/2$ without changing it. Thus for $x=\theta n$,
$$
 (Lf)_n/f_n =2-\cos x-\frac{f_{n+1}+f_{n-1}}{2 f_n}
 \le 2-\cos x-\rho\cosh(ax).
$$

For $0\le y\le 1/100$, integrating $e^{-y}\ge1-y\ge0.99$ twice gives $e^{-y}\ge1-y+0.49 y^2$. Substitution of $y=\theta/2+\theta^2/12$ gives
$$
 \rho\ge1-\theta/2+\theta^2/26,\qquad
 \rho a^2\ge1-0.17\theta,\qquad \rho a^4\ge1,\qquad \rho a^6\ge1.
$$
For $x\ge0$, the sixth derivative of $\cos x+\rho\cosh(ax)$ is $-\cos x+\rho a^6\cosh(ax)\ge0$. The odd derivatives of orders one, three and five vanish at zero. The fourth derivative there is at least 2. Integrating and using evenness gives, for every real $x$,
$$
 \cos x+\rho\cosh(ax)
 \ge 1+\rho+(\rho a^2-1)x^2/2+x^4/12
 \ge 2-\theta/2+\theta^2/64.
$$
Indeed $x^4/12-0.085\theta x^2\ge-3(0.085)^2\theta^2$ and $1/26-3(0.085)^2>1/64$. Multiply the row inequalities by $f_n^2$, sum and take the Rayleigh quotient to obtain the upper bound on $\mu$. UniformGround.lean checks these wrap and summation steps in trial_clock_upper, whose integer parameter $m$ is $M/2$. Its Rayleigh hypothesis holds for every real test vector by the spectral theorem applied to the least eigenvalue of the cyclic real symmetric clock matrix. Values outside the centered window are unused.

## Skew bound on the exact ground vector

Take an exact normalized ground vector $g$ of $L$ and define $h=(S_1+iS_2)g$. In the clock coordinates
$$
 h_n=-\sin(\theta n)g_n+(g_{n-1}-g_{n+1})/2.
$$
Let $b=2\tan(\theta/2)$, so $\theta\le b\le2$ by thetaA_bounds in UniformConstants.lean. For $r,s\in\{-1,1\}$ the Weyl relation gives
$$
 [U^r,V^s]=-irs\,(b/2)(U^rV^s+V^sU^r).
$$
Expansion gives $[S_1,S_2]=ib(C_1C_2+C_2C_1)/2$. The cross term in the squared norm of $h$ has the **minus** sign. Set $P=L_1^2+L_2^2$, $m=\langle g,Pg\rangle$. Then
$$
 \frac{C_1 C_2+C_2 C_1}{2}=I-L+(L^2-P)/2,\qquad
 2P-L^2=(L_1-L_2)^2\ge0.
$$
Using $S_j^2=2L_j-L_j^2$ gives
$$
 \|h\|^2=2\mu-b(1-\mu+\mu^2/2)-(1-b/2)m,\qquad m\ge\mu^2/2.
$$
Thus $\|h\|^2\le 2\mu-\theta(1-\mu/2)^2-\mu^2/2\le 11\theta^2/32$. The last step uses $2\mu\le\theta-\theta^2/32$ and $\theta\mu-\mu^2/2\le3\theta^2/8$ for $\mu\le\theta/2$. No commutation of $L_1,L_2$ was assumed.

## Actual trial and grading

Use the oriented gammas $\gamma_0,\ldots,\gamma_3$. The commuting Hermitian involutions $J_1=i\gamma_0\gamma_1$ and $J_2=i\gamma_2\gamma_3$ have a common unit vector $e$ with signs $(-1,-1)$. Indeed $\gamma_0$ and $\gamma_2$ flip the first and second signs, respectively, so all four joint sign spaces have equal dimension one. For the direct ordering one may take the zero-based spin vector $e_2$. For each ordering $\Gamma=-J_1J_2$ since the permutation is even. Hence $\Gamma e=-e$, $\gamma_1 e=i\gamma_0 e$, $\gamma_3 e=i\gamma_2 e$. The vectors $\gamma_0 e,\gamma_2 e$ are orthogonal.

Take $v=g\otimes g\otimes e$, $c=1-2\mu\ge1-\theta\ge0.984$, transporting $v$ back by the unitary changes of basis. In the source convention $A=W.H0$ is $-I$ plus both scalar plane Laplacians plus the skew gamma differences. The scalar part of $(A+cI)v$ vanishes exactly. Its skew part is
$$
 i h\otimes g\otimes\gamma_0 e+i g\otimes h\otimes\gamma_2 e.
$$
The adjoint changes only the skew sign. With $\|v\|=1$ the two-sided trial is therefore
$$
 \|(A+cI)v\|^2+\|(A^\dagger+cI)v\|^2
 =4\|h\|^2\le(11/8)\theta^2<(3/2)\theta^2.
$$
These choices satisfy PlaneVector in PlaneAssembly.lean, so matching_trial supplies ScaleTrial at zero offset. The independent complementary estimate still requires a scalar spectral gap. The trial argument does not establish any support-wide multiplicity floor.

Run **python3 -I -B check_uniform_trial.py** to check the symbolic identities, rational interval bounds, commutator normal ordering and sign control. UniformTrial.lean proves the continuous Gaussian symbol comparison and scalar residual inequalities. UniformGround.lean handles the cyclic row comparison. KineticPair.lean, KineticBound.lean and PlaneAssembly.lean prove the operator calculation from the magnetic relations and PlaneVector. [ClockUpper](ClockUpper.lean) proves the upper bound directly for the actual finite matrix, using the lower form inequality from [UniformHarper](UniformHarper.lean). [PhysicalSeed](PhysicalSeed.lean) closes the unitary identification and the negative grading in Lean via [DoubleClock](DoubleClock.lean) and [ScaleInputs](ScaleInputs.lean).
