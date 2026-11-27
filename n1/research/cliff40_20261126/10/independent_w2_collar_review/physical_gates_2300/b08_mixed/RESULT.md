# Original N36 mixed electric–magnetic fixed-field Ward bracket
Frozen source files and SHA require `python3 -W error -B check_mixed.py > receipt.json` (~0.75s, one CPU). No sampling/GPU/Git. Bare masses are -1/20155392, 0, +1/20155392 on the same exact links, not calibrated physical terminal β0.

Actual N36 AP field: U0=U3=I, U1=q at t=1,12,13 and I otherwise, q=3/5+(4/5)(−iσ3). Add static U2(x1)=r^x1, r=−iσ3 with order 4 dividing 36. Every positively oriented 12 plaquette is r, including the periodic seam, and its original four-leaf clover F12^3=2 in T3=−iσ3/2 convention. F01^3 at t=0,11,12,13 equals E,E,E,−E with E=4/5. The other four planes vanish. The action is S_g=N^4+(8/5)N^3=8771328/5. The space-dependent Abelian potential has nontrivial action but uniform clover on each spatial slice. Both source and sink select neutral color3; its Wilson operator and all its forest transports are translation invariant in space, so the original spatial sink sum exactly selects p_space=0 despite nonconstant U2. No volume factor remains. This is the original full χ with magnetic and electric pieces, not a changed probe. U0=I and AP imply the FULL D_W has Re≥m+1/648 over the bracket (remaining spatial covariant differences are PSD), so the marked inverse conditional at this link field is well defined.

Let a=1+m, M=2, y0(t)=(a^(35−t)−a^(t−1))/(2(1+a^36)), y1(t)=(a^(35−t)+a^(t−1))/(2(1+a^36)); the neutral kernel is y0 I+y1 γ0. In trace conventions of the pinned full-probe source, c1=4(E²+M²)y0(12), c2=4(M²−E²)y1(12), tau1=2E²(y1(13)+y1(11)), tau2=−2E²(y0(13)+y0(11)). Pure electric S0=−T0 still cancels in P; the magnetic S0 contribution is 2M² times the difference y1(13)−y1(11) or y0(13)−y0(11) in channels one and two, respectively. Thus
```
P(m)=s2*tau1−s1*tau2
    = 8M²E² [y0(13)y1(13)−y0(11)y1(11)]
    = 2M²E² a^20 (1−a^4) (1+a^24)/(1+a^36)^2 .
```
For a>0 near 1, this has precisely one root (m=0), P'(0)=−256/25, with positive and negative strict endpoint signs. At t=11,12,13, y0 has sign(m) and y1 strictly positive. Consequently c1*tau2≤0, c2*tau1>0, so D<0 on the entire same bare mass bracket. Uniform explicit reserve: |m|<10^-7 implies for all 0≤j≤36 that 999/1000<a^j<1001/1000 by Bernoulli and binomial geometric majorization. Hence y1≥999/2001>49/100 and D≤−16 E²(M²−E²)(49/100)^2<−8. All six marks reproduce directly and via native 36→12 contact+exchange separately at each of three exact rational nodes.

| m | P | D |
|---|---:|---:|
| −1/20155392 | +5.080526972695624e−7 | −8.601600853523454 |
| 0 | 0 exact | −5376/625 exact |
| +1/20155392 | −5.08052571235637e−7 | −8.601599146466603 |

This is a fixed-field normalized mark calculation, not an ensemble integral, no bound on physical β0, and not an advancement for the reflected negative-only physical chart (positive diagnostic endpoint is outside it; negative chart ends at a zero, not a strict sign). Also not N36 H4: dropping the gauge integral would change the problem; the nonlinear ratio uses ensemble first integrals before forming P and D. Useful falsification/control: the *original* full-probe aperture does support a strict D-safe bracket in a genuine configuration, so electric-only zero is a restricted-field obstruction, not an algebraic identity of the full native observable.
