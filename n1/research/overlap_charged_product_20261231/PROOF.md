# Reading both ends of a charged product

We need a lower power that is strictly positive and some finite upper power. This distinction allows an argument that stops short of identifying the coefficient of the full asymptotic law. The [source](../overlap_adjoint_20261205/overlap_running_witness_dec25.md) uses a sharper product theorem for other purposes.

## 1. Which limit telescopes

Use a single available history through level $N$, with $q\le N$. All constants below are uniform in the history under test. Use $L>1$ and $\kappa>0$. The [local input](MarkedProduct/Local.lean) is modeled on [Running witness (4)](../overlap_adjoint_20261205/overlap_running_witness_dec25.md#L157-L168). Suppose that
$$
 u_j=\lim_{\delta\downarrow0}(J_{j+1}(\delta)-J_j(L\delta)),\qquad
 |J_j(\delta)-\kappa\log(1/\delta)|\le C
$$
for $j<q$ in the first formula and $j\le q$ in the second, where the second bound need only hold eventually at each fixed $j$. These are real right limits. In particular the two cuts in the difference have a prescribed relative scale.

For each $k\le q$, evaluate the $j$th difference at $L^{k-1-j}\delta$ for $0\le j<k$. All these arguments tend to zero from the right. The sum is exactly $J_k(\delta)-J_0(L^k\delta)$. Subtract the two pole terms **before** taking the limit. The [resulting prefix bound](MarkedProduct/CommonCut.lean) is
$$
 |E_k|\le 2C,\qquad E_k=\sum_{j<k}(u_j-\kappa\log L).
$$
Only finitely many fixed rescalings occur in this proof. A uniform rate of convergence of the differences in $j$ is unnecessary.

[Abel summation](MarkedProduct/Abel.lean) uses $w_j=1/\beta_j$. The identity
$$
 \sum_{j<q} (u_j-\kappa\log L)w_{j+1}
 = E_q w_q+\sum_{j<q} E_j(w_j-w_{j+1})
$$
keeps the **next** coupling in the original sum. The [track](MarkedProduct/Couplings.lean) consists of the positive linear bounds $a(j+1)\le\beta_j\le A(j+1)$ and the step bound $|\beta_{j+1}-\beta_j|\le D$. In particular
$$
 |w_q|+\sum_{j<q}|w_j-w_{j+1}|
 \le a^{-1}+\frac D{a^2}\sum_{j<q}\frac1{(j+1)(j+2)}
 \le a^{-1}+\frac D{a^2}.
$$
This estimate permits changes of sign of the step. The [harmonic comparison](MarkedProduct/Harmonic.lean) gives $\log(q+1)-1\le\sum_{j<q}1/(j+2)\le\log(q+1)$.

Write $\widetilde\lambda_j$ for the auxiliary factor and $v_j$ for the actual one. Assume $x_j\ge d(j+1)$ with $d>0$, $|P_j|\le C/x_j$ and, for $j<q$,
$$
 \left|\log|\widetilde\lambda_j|-(P_{j+1}-P_j)-u_j/\beta_{j+1}\right|
 \le C x_{j+1}^{-5/4}.
$$
Lean uses real logarithms, which agree with log modulus off zero. Nonvanishing is checked separately. The error sum is at most
$B=C d^{-5/4}\sum_{n\ge1}n^{-5/4}$.
The series in `tailBudget` includes a zero term at $n=0$ by the real-power convention. Put $C'=C+C/d$, $\gamma=\kappa\log L/A$, $\Gamma=\kappa\log L/a$ and
$$
 R=2C'+2C'(a^{-1}+D/a^2)+B.
$$
[Telescope the local term](MarkedProduct/Expansion.lean) to get
$$
 \gamma\log(q+1)-R-\gamma
 \le\sum_{j<q}\log|\widetilde\lambda_j|
 \le\Gamma\log(q+1)+R.
$$
In particular no assumption on a limiting slope of the coupling occurs here.

## 2. Why the placement at level zero matters

Follow [the two representations of the marked tangent](../overlap_adjoint_20261205/overlap_running_witness_dec25.md#L350-L405). For $s=0,q$ the input is the identity
$$
 \left(\prod_{s\le j<N}v_j\right)U_s
 =\left(\prod_{s\le j<N}\widetilde\lambda_j\right)H_s.
$$
Both placements use the same $v,\widetilde\lambda$ and endpoint $N$. The complex readings may differ at the two levels.

Here is a sufficient test for the readings. For a pair of opposite phases with possibly different projections $u,v$, compare $(ue^{it}+ve^{-it})/2$ with $z$. The [error](MarkedProduct/Spin.lean) is at most
$$
 |(u+v)/2-z|+|(u-v)/2|\,|t|+|z|t^2/2 .
$$
Use $\cos t$, $\sin t$ and the triangle inequality. In particular the linear error cannot simply be discarded for different projections. For each reading take a finite sum of such terms with $\sum z=1$. For $H_s$, require that the sum of these errors and the absolute remaining error be at most $1/4$. For $U_s$, bound the remaining error by $Q_s$ with $Q_N\le0$ and
$Q_i\le Q_{i+1}/2+e_i$, $e_i\le b$ on $[s,N)$, $b\ge0$. [Backward iteration](MarkedProduct/Long.lean) gives $Q_s\le2b$. The sum of short errors plus $2b$ must fit in $1/4$. The tests leave the wave and path estimates of the accepted spin as hypotheses. The [thermal comparison](../overlap_adjoint_20261205/overlap_window_match_dec25.md#L628-L670) motivates the fixed tolerance. The actual comparison must use the phases and signs of the physical spin.

Consequently both $U_s,H_s$ lie within $1/4$ of one. In the version with direct [placements](MarkedProduct/Placement.lean) these disks can be given at once. For **every** $j<N$ assume $\widetilde\lambda_j\ne0$. Then the auxiliary suffix is nonzero, and the displayed identity gives the same conclusion for the actual suffix. Divide the two modulus comparisons. With $p_q=\prod_{j<q}v_j$ this [proves](MarkedProduct/Cancel.lean)
$$
 \frac9{25}\prod_{j<q}|\widetilde\lambda_j|
 \le |p_q|\le \frac{25}9\prod_{j<q}|\widetilde\lambda_j|.
$$
Combining with Section 1 gives [the explicit result](MarkedProduct/Endpoints.lean) with $c=9e^{-R-\gamma}/25$ and $C_1=25e^R/9$. Each power bound also holds on the [closure](MarkedProduct/PrefixLimits.lean) of these possible prefix values at that fixed $q$. This last set is defined by inequalities and identities. Membership in it alone does not identify a microscopic source.

## 3. From the lattice to one charged test

Fix a pair of time-ordered tests in the unit ball with $I>0$ given by the mass profile integral of [Running witness (18)](../overlap_adjoint_20261205/overlap_running_witness_dec25.md#L449-L468). The stronger public hypotheses quantify over such profiles. The [positive test](../overlap_charged_wave_20261231/ChargedWave/Profiles.lean) lets us use just one. Denote the geometric scale step by $h>0$ and the original field normalization by $\ell>0$ (called `mesh` in Lean). The latter corresponds to the $h$ in the original factor $h^4$.

For $a_0>0$ set
$$
 r_m=e^{-hm},\quad q=q(m)=\left\lfloor\frac{\log a_0+hm}{\log L}\right\rfloor_+,
 \qquad a_q=a_0/L^q,\qquad \rho=r_m/a_q.
$$
[Eventually](MarkedProduct/Index.lean) $1/L<\rho\le1$. The tier tends to infinity and is at most linear in $m+1$. Thus [thresholds](MarkedProduct/Tiers.lean) gives $|p_q|\to\infty$ uniformly over admissible witnesses and $|p_q|\le K(m+1)^k$ for a fixed integer $k$. Such a uniform lower bound means that every available witness at late $m$ must meet the threshold. Existence still matters.

**Finite version.** In [Grid](MarkedProduct/Grid.lean), the actual $v_j$ is the even component of the step in the chart of the finite history $(i,N)$. Use the product estimate and suppose the value after transporting the sum in both ordered slots is within relative error $\eta<1$ of $6a_0^6 I/(\pi^4\ell^4)$. Both conditions hold for all sufficiently late $m$, then all sufficiently large $i$ depending on $m$, then all sufficiently large $N$ depending on $m,i$. The [weaker one-profile result](MarkedProduct/Product.lean) allows any fixed positive target. In this version the marked readings can already be supplied within the two disks.

Replacing $p_q$ with $|p_q|$ leaves the bilinear value unchanged, since a common minus sign occurs twice. Pass to the selected indices and take a common threshold over the required offsets of a block, of length at most 21. [Single](MarkedProduct/Single.lean) verifies the previous finite test with a diverging lower price and a polynomial upper price. The original two-point function, the corresponding undivided determinant and the same nonzero vacuum enter through [the preceding proof](../overlap_charged_wave_20261231/PROOF.md). Tests on separately normalized histories would not justify that step.

**Selected version.** The [layer input](MarkedProduct/Original.lean) gives actual arrays at the selected periods and cutoffs $s.p(i),s.c(N)$. For every fixed $q$ the input of Section 2 holds eventually in $i$, then eventually in $N$. For each fixed $j$ the factors converge first as $N\to\infty$ for sufficiently late $i$, then as $i\to\infty$. Only $j<q$ is used in passing to each product limit. Finite intersection and continuity of multiplication place the selected prefix in the closed set used in Section 2. This does not interchange a moving $q$ with either limit.

In the six-dimensional column space put $e=e_++e_-$, the sum of the first two coordinate vectors. For the [mass block](MarkedProduct/Entry.lean) require
$$
 L^3 M_j e_+=b_j e_+ + c_j e_-,\qquad
 L^3 M_j e_-=c_j e_+ + b_j e_-,\qquad b_j+c_j=v_j,
 \qquad T_j(M_je)=e.
$$
All entries can be complex except the stipulated real sum. Neither invertibility in the other directions nor separate information about $b_j-c_j$ is required. Define $y_q=a_q^4 T_{q-1}\cdots T_0 e$. From $v_j T_je=L^3 e$ obtain
$$
 p_q y_q=a_0^4L^{-q}e.
$$
The [induction](MarkedProduct/Inverse.lean) applies each inverse in order. There is no commutation of operators on the rest of the space.

Write $x_m$ for the selected, ordered, dilated observation of $n.\phi+n.\bar\phi$ in both slots, multiplied by $r_m^{-2}$. Require the identified reading $r_m^2 x_m=F_m(y_q,y_q)$ as in [the transport and centering (14)–(16)](../overlap_adjoint_20261205/overlap_running_witness_dec25.md#L407-L436). $F_m$ is complex bilinear. The exact [rescaling](MarkedProduct/Rescale.lean) is
$$
 p_q^2 x_m=\frac{a_0^6}{\ell^4}\frac{\ell^4 F_m(e,e)}{\rho^2}.
$$
Use [the four channel comparisons](MarkedProduct/Branches.lean) in the normalization of [the free value (21)](../overlap_adjoint_20261205/overlap_running_witness_dec25.md#L473-L493). Each diagonal reading after multiplying by $\ell^4$ tends to zero. From each mixed entry subtract $\rho^2\,3I/\pi^4$ before taking its limit to zero. The factor $\rho$ can oscillate. The sum then differs from $\rho^2\,6I/\pi^4$ by $o(1)$. Already a fixed absolute error at most $3I/(L^2\pi^4)$ suffices in [calibrated](MarkedProduct/FreeScale.lean), because division by $\rho^2$ costs at most $L^2$. Thus $p_q^2 x_m$ is within one half of the positive target in relative error. In particular both an upper and a strictly positive lower bound hold for its modulus.

[Selected](MarkedProduct/Selected.lean) now gives $x_m\to0$. Exponential decay $|x_m|\le C\theta^m$ with $0<\theta<1$ would give $|p_q^2x_m|\to0$, contradicting the lower bound. This also proves the finite-block trace test at every fixed length. The conversion back to the raw pair uses the selected programme's correlation identity. [Entry](MarkedProduct/Entry.lean) supplies precisely the two identical labels at the new limit in `withLimit`. This path does not use the finite version's hypothesis on the transported lattice observable.

## 4. Boundaries and next steps

* A common subsequence of **unrescaled** differences is insufficient. In [Oscillation](MarkedProduct/Oscillation.lean), $L=\exp(1)$, $\kappa=1$ and $J_j(\delta)=\log(1/\delta)-\tfrac12\cos(\pi\log(1/\delta))$. The differences are zero at $\delta=e^{-2n}$ and two at $\delta=e^{-(2n+1)}$. [Incompatible](MarkedProduct/Incompatible.lean) takes the first sample, $\beta_j=j+1$, unit factors, matching readings and zero local error. The product stays one, below every positive power eventually. A genuine right limit as in Section 1 rules this out. A weaker assumption controlling all needed rescalings could work too.
* For $q=1,N=2$ take auxiliary factors $(1,1)$. The pairs $(9/25,5/3)$ and $(25/9,3/5)$ for the actual factors attain the two endpoint constants. If the common last factor is zero, both placements can hold for every first factor. These [examples](MarkedProduct/Sharp.lean) concern the placement inequality only. They make no claim of physical realizability.
* The missing analytic work is to verify the step and pole estimates on the fitted trajectory, evaluate both products against the same marked insertion with sufficient phase and tail control, and match the short-distance measurements, including vacuum centering. For the selected route this also requires the fixed-layer limits and identification of the six-dimensional maps. The auxiliary arrays in the Lean conditions are existential. A physical application must exhibit these witnesses on the claimed family and check the displayed identities there. In particular this proof supplies neither the full law (19) nor its asymptotic coefficient, the axial comparison or a nonzero condensate.
