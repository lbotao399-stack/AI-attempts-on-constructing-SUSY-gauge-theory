# R120 additional actual angular-kernel ingredient: resultant shift rather than sum of absolute jump angles

D06 Issue #300 / PR #303, original Wilson–Majorana only, human operator Renko6626, native Dot root, input 14d627ab34a6fa5379a6ba8eabb90cd403a20521, no Codex. Uses the actual original log angular measure v_beta and scaled moment limit of angular_levy120.md and its independent review. This is a theorem about **auxiliary angular integration variables for the log generator** and the price of their resultant group rotations. It is not a model for independent gauge links, not the full paired commutator estimate.

## 1. Quantitative centered projection moment of one actual paired angle

Normalize the finite measure theta² v_beta(g) dg to a probability pi_beta, with total mass I_beta=(3+o(1))/beta by angular_levy120. Write a quaternion g=(cos theta, sin theta n) with n uniform on S² independent of theta (central angular law). For any possibly randomized *radial* interpolation factor t∈[-1,1] (law may depend on theta, independent of n), let G=(cos(t theta), sin(t theta)n), alpha=E cos(t theta). All estimates below are uniform in such laws, including t=±1 and the signed triangular interpolations used to pair second differences. E G=alpha is scalar. Since 1-cos(t theta)≤1-cos theta=u²/2, the exact scaled angular moment/density implies 0≤1-alpha≤C/beta² and alpha≥0 for sufficiently large beta. Put q0=19/20.

For every unit Euclidean quaternion direction v, for all real |q|≤q0 and all large beta, **uniformly** in v and the stated radial interpolants,
```
E exp(q beta <v,G-alpha>) <= exp( (11/10) q² ).             (1)
```
Here no site/J factors or physical state are included. To prove it, let z=beta u; under the normalized pi_beta law z converges weakly to M/3 of angular_levy120. Its tails are uniformly exponential below rate one, with all polynomial weights: pi_beta is (theta/u)² M_beta divided by its mass(→3). Write X=beta <v_vec,n> sin(t theta), and Y=beta <v,G-alpha>. Then |X|≤z, |Y-X|≤(z²+C)/(2beta) up to a fixed multiplier (since centered scalar change is O(beta^-2) on average); also |Y|≤z+C/beta from the quaternion chord bound. For q=0 define H(q,x)=x²/2 and otherwise H(q,x)=(exp(qx)-1-qx)/q². On bounded x and q in the fixed compact interval it is uniformly continuous, and globally |H|≤x² exp(q0|x|)/2 from the Taylor integral. Truncate to z≤A, take beta→∞ and then A→∞, using the stronger exponential tail at a q'∈(q0,1). This proves E H(q,Y)−E H(q,X)=o(1) uniformly in all q,v and radial laws. Because E Y=0 and X symmetric given theta,t, averaging the uniform direction and the nonnegative even Taylor series gives
```
E H(q,X) <= E [(sinh(q0 z)/(q0 z)-1)/q0²].
```
The right converges to [mproj(q0)−1]/q0², where
```
mproj(q) = (1/3) integral sinh(qz)/(qz) M(dz)
          = ((1-q²)^(-1/2)+2 asin(q)/q)/3.
```
Indeed averaging exp(quaternion spatial projection) over S² is sinh(qz)/(qz); analytic continuation of the finite Fourier transform F''(p)+2F'(p)/p in angular_levy120 or its absolutely convergent even series gives this formula for |q|<1. Its continuous value at q=0 is one. The needed numerical bound is strict: sqrt(39)>156/25 by squares, asin(19/20)<63/50 by the alternating sine Taylor lower bound through degree 7 (63/50<pi/2), so
```
[mproj(19/20)-1]/(19/20)^2
 < [(20/(156/25)+2*(63/50)/(19/20))/3-1]/(19/20)^2
 < 27/25 < 11/10 .
```
Thus E exp(qY)=1+q² E H(q,Y)≤exp((11/10)q²) eventually. This proof retains the actual isotropic directions; replacing them by absolute theta magnitudes would cost the substantially larger radial exp moment.

## 2. Actual resultant concentration in a sparse corrected roster

Consider n independent paired angular variables from the above law (their radial interpolation choices can differ but the variables are independent), assigned in any deterministic roster/order to m corrected stored links. Use n_e variables on edge e. Put Q_e=ordered product of their G, and s=sum_e |Q_e−1| in Euclidean quaternion/chord norm. For a single edge use the recursive left product Q_i=G_i Q_{i-1}, with Q_0=1. Right multiplication by unit quaternion preserves the Euclidean norm and is linear orthogonal. The exact centered recursion
```
Q_k - product_{i<=k} alpha_i = sum_{i<=k} (product_{j>i}alpha_j)(G_i−alpha_i) Q_{i-1}
```
holds by telescoping, with scalar product coefficients in [0,1]. For each deterministic unit direction w, conditional on the previous variables the projection is that of G_i−alpha_i in another unit direction. Applying (1) with the scalar coefficient included and iterating the conditional expectations proves
```
E exp(q beta <w,Q_e-product alpha_i>) <= e^{(11/10)n_e q²}.
```
This also holds under deterministic right products by switching orthogonal multiplication sides. Independence of the *auxiliary* variables across edges gives the product moment for every tuple of unit directions.

Fix any finite Euclidean unit-direction net N in S³ so every nonzero vector has dot product ≥(1−epsilon) times its length with a member, epsilon=1/200. Such a finite net exists by compactness; its cardinal K is a fixed absolute constant. Since sum_e (1−prod_i alpha_{e,i})≤C n/beta², for every r≥0 and 0≤q≤q0 a union bound over K^m direction tuples gives
```
P(s>=r) <= K^m exp[-(1-epsilon) q beta r+(11/10)n q²+C q n/beta].
                                                               (2)
```
This is valid without assuming that individual jumps commute. Crucially it prices the **resulting shift of the wavefunction**, not the sum of the lengths of every intermediate angular variable. We study m=o(beta), n≤beta/40 (includes a bounded fraction of the O(beta) possible ad orders on the sparse foreign roster R119). The factor K^m is exp(o(beta)); the drift term is O(1). At r=43/100, q=q0, the exponent gain before K^m is
```
(199/200)*(19/20)*(43/100) - (11/10)*(1/40)*(19/20)^2
 = .38163875 > 3/8 .
```
Thus the probability of a resultant chord sum >.43 is exp[-(.38163875-o(1))beta], a physical-rate angular tail *as a probability*, if later paid linearly in a midpoint norm. This is independent of total elapsed absolute chord and can be much better than multiplying radial exp moments at every jump. A square root of this probability would **not** suffice for the minimal physical window.

There is also a real near-shift weight estimate. Put c=2*(1.01)^2, as in R119 actual real-shift norm sqrt(v ratio). For r≤s0=.43, optimize (2) over q≤q0. Set a=1−epsilon, B=(11/10)/40, r*=2Bq0/a. For r≤r* the exponent cost (a²/(4B))r² exceeds c r². For r≥r* use q0: a q0 r−B q0²−c r² is concave and positive at both r=r* and r=s0 (r*≈.0525; at s0 the margin is more than .0044). Consequently the optimized tail bound is K^m O(1) e^{−c beta r²} on [0,s0], and integrating the elementary positive tail formula yields
```
E [1_{s<=s0} exp(c beta s²)] <= C(1+beta) K^m = exp(o(beta))
```
on the sparse roster. It controls the pure real scalar weight of the R119 estimate at resultant rotation. More generally for n=o(beta) the same conclusions are immediate and the far exponential improves. No C^m power is quietly replaced by a fixed constant when m is large; it is only subexponential in beta, and would need to be charged to a strict path-length slack for an actual high-revisit source.

## 3. Exact boundary of this result

For iterated commutators, the paired integrals include actual coefficient derivatives and paired-shift wavefunction derivatives. If those can be bounded uniformly in real angular directions and the resultant shift formed by the independent radial interpolants above, the unweighted angular product integral is I_beta^n times (2) or the weighted near bound. But an arbitrary angular-dependent signed cutoff **cannot** be inserted prior to inversion pairing without accounting for derivatives of the cutoff, and the exact operator's intermediate shifts and derivative order still need a valid norm decomposition. In particular, (2) is not a physical residual proof until the midpoint error (not a square-root probability norm) and actual ordered site factors have been paid. This note neither proves the remaining order n>beta/40, nor the true relative separated commutator, nor source/contact reconstruction. It only supplies an explicit alternative to the previous sum-of-absolute-angles Chernoff factor for the actual angular log kernel, with no artificial radial approximation.

Finite Lean/exact Python checks certify the scalar guardrails, noncommutative telescoping and quaternion orthogonality, not the analytic asymptotics or source estimates.

Author actual replay: Lean 4.36/mathlib lake env lean -t0 -DwarningAsError=true Walk120.lean exit 0, nine finite declarations, only standard propext/Classical.choice/Quot.sound or fewer, no sorryAx; python3 -I -B verify_walk120.py exit 0: 243 exact nonlinear quaternion products with centered recursion, 50 projection-series controls, 431 optimized rational tail guards. Independent review pending.
