# The integrated divisor, its finite-depth tail and the terminal packing

Throughout, $d=3^i$, $m_s=n_0 L^s$, $V_s=(dm_s)^4$, and $V=V_0$. Use AP Target 31–68 and AP Hierarchy 128–164. The displacement coordinate $z$ is distinct from the wave. The analytic inputs below are exactly the indicated statements in the pinned notes. Their construction from the finite regulator remains outside this argument.

## 1. Deficits on selected and finite families

For a finite U01 source request at the massless fitted regulator, the literal functional is the ratio of the two product-Haar integrals in ActualU1FiniteInput 74–86. The numerator uses the ordered field word. Moving odd labels to the left has its own sign. The denominator uses the empty word at the same coupling. Linear combinations and counterterms must be expanded in those conventions. FiniteMeasure 22–35,57–69 retains the original undivided sources on sectors where an empty coefficient can vanish. The unmarked integrated vacuum $Z$ is positive. Write $D_{i,N}=e^{-u_0} Z$ with the original scalar compensation restored once, and apply the same factor to the numerator $J$.

**Uniform deficit on the selected family.** On the common sequence $N_j$ of Target 13–24, choose the real target and then retain the prescribed subsequence of periods as in Target 59–84. At each retained $i$, eventually in $j$,
$$
 D_{i,N_j}\ge \tfrac12 e^{(M-b)V}.
$$
The deficit $b\ge0$ can be common. The onset need not be common. The factor $1/2$ comes from convergence to a strictly positive limiting lower bound, as in ActualU03PartitionSelection948 53–62. At a zero the deficit is infinite. At level $s$ the sign of the offset is fixed by
$$
 -\log(e^{-u_s}Z)/V_s
 =-\log D_{i,N_j}/V_s+(u_s-u_0)/V_s .
$$
With $w_0=|M-b|+\log2$ this is at most
$w_0 L^{-4s}+C(1+\log x_s)/(L^4-1)$
by summing the step prices at volumes $V_l$, $0\le l<s$. The factor $1/(L^4-1)$ is the sum of $L^{-4k}$ starting at $k=1$. This is the pressure input to the heat estimate.

**A weaker bound at every finite depth.** The following refinement uses the finite-depth statements before subsequence extraction. Small (1) and Periods (3), transferred by AP Hierarchy 133–149, give holomorphy on the unit disk, the upper bound $e^{MV}$ there, nonnegativity on the real interval, and a point $y\in[-1/8,1/8]$ with value at least $e^{-AV}$ for every period index $i\ge0$ and depth $N\ge1$. The point can depend on both indices. Increase the constants so $M,A\ge0$ and $M+A>0$. Put
$$
 I=(0,1/8),\qquad
 B_{i,N}(z)=M-V^{-1}\log D_{i,N}(z),\qquad
 \tau=\frac{\log(3/2)}{2(M+A)}
$$
on $I$, with $B_{i,N}=+\infty$ at zeros. Then
$$
 \sup_{i\ge0,N\ge1}\int_I e^{\tau B_{i,N}(z)}\,dz
 \ \le\ e^{3\tau(M+A)}(1/8+4\sqrt2).                         \tag{1}
$$

To prove this fix $i,N$. Use the disk of radius $r=3/4$ about $y$, and remove the $q$ zeros $a$ in $|a-y|\le1/2$ with multiplicities by the factors
$$
 B_a(z)=\frac{r(z-a)}{r^2-\overline{(a-y)}(z-y)} .
$$
Write $F=D_{i,N}/\prod_a B_a$. The factors have unit boundary modulus and $|B_a(y)|\le2/3$. By the maximum principle $U=MV-\log|F|$ is nonnegative and harmonic on the inner disk, and
$$
 U(y)+q\log(3/2)\le(M+A)V.
$$
For $z\in I$, $|z-y|\le1/4$, so Harnack gives $U(z)\le3U(y)$. If $q=0$ this proves (1). Otherwise $\tau q/V\le1/2$. Apply convexity of the exponential to the average of the $q$ logarithmic losses to obtain the bound below.
$$
 e^{\tau B_{i,N}(z)}
 \le e^{3\tau(M+A)}\,q^{-1}\sum_a |B_a(z)|^{-\tau q/V}
 \le e^{3\tau(M+A)}\,q^{-1}\sum_a
        \sqrt{2/|z-\operatorname{Re}a|}.
$$
Indeed $1/|B_a(z)|\le 2/|z-\operatorname{Re}a|$ and the right side inside the square root is at least one. Each translated integration interval lies in $[-1,1]$, so the cost per averaged term is at most $4\sqrt2$. The finitely many singular points do not affect the integral. This strengthens the first-moment use of the factors in Target 26–55.

Consequently for almost every target $z\in I$ there is a finite $B_*(z)\ge0$ such that, simultaneously for all $i\ge0,\ N\ge1$,
$$
 D_{i,N}(z)\ge
 \exp\!\left(\left[M-B_*(z)-\frac{2}{\tau}
             \big(\log(i+1)+\log(N+1)\big)\right]V\right).       \tag{2}
$$
Indeed integrate the sum of $e^{\tau B_{i,N}}/[(i+1)^2(N+1)^2]$ using (1). Its value $S(z)$ is finite almost everywhere. Take $B_*=\tau^{-1}\log(1+S)$ and bound each summand by $S$. Intersect this full-measure set with the original good set **at target selection**. This does not assign (2) to a previously fixed exceptional target. The compactness and Fatou argument giving the stronger selected bound is unchanged.

For a numerator estimate of the form in §2 with $\varepsilon=\rho^N$, $0<\rho<1$, (2) alone pays the denominator on any family with
$$
 V\,[1+\log(i+1)+\log(N+1)]=o(N)
$$
provided the numerator bounds hold on that family with common constants. In particular it suffices that $d^4\log(N+1)=o(N)$ as $N\to\infty$, since $i=\log_3 d$. This conclusion concerns the price of division. It does not extend a numerator theorem past its own onsets. The extra logarithm in (2) cannot simply replace $b$ in a uniform per-tile pressure estimate or pay an arbitrary small algebraic gain.

**A common deficit on prescribed finite-depth samples.** One can also keep the *constant* pressure bound on additional samples by selecting the periods jointly. Before choosing the target, prescribe any probability weights $\pi_i$ on the positive depths for each $i$, omitting terms of zero weight. In particular a point mass may specify an arbitrary depth $N(i)$, even a skipped one. After the original common depth extraction let $B_{i,\infty}=M-V^{-1}\log D_i$ denote the limiting deficit. Fatou in $j$ and (1) give the same integral bound for $e^{\tau B_{i,\infty}}$. Thus the following function has integral at most twice the right side of (1), uniformly in $i$.
$$
 Q_i=e^{\tau B_{i,\infty}}+\sum_{N\ge1}\pi_i(N)e^{\tau B_{i,N}}.
$$
Apply Fatou along any prescribed increasing sequence of period indices. At almost every target one may choose infinitely many of its periods with $Q_i\le H<\infty$. On all these periods the limiting deficit is at most $\tau^{-1}\log H$, so the original eventual half-floor survives. Simultaneously, for each $0<\sigma<1$,
$$
 \pi_i\{N:B_{i,N}>\tau^{-1}\log(H/\sigma)\}\le\sigma .
$$
For a point mass the sampled deficit itself is at most $\tau^{-1}\log H$, without an onset. Uniform weights on any preassigned finite window give the stated fraction of good depths. These conclusions follow from the individual summands or Markov's inequality. They require no change to the collar, wave or spin. For a countable list of sampling rules take a mixture with strictly positive weights and divide $H$ by the corresponding weight for each rule. For a finite list of spin choices sum the corresponding $Q_i$'s after common depth extraction as in AP Hierarchy 145–149. A countable collection of prescribed period sequences uses the intersection of the good target sets and can have different retained subsequences. The sampling rules must be fixed independently of the target. This result gives no bound for the worst depth of a growing window, or for a sequence chosen afterwards using the bad set.

## 2. The ordered pair with exceptional coefficients

The operator hypothesis of Sprint22PeriodEstimate 51–60 is stronger than the vector decomposition exhibited in Reset 25–45. For example, a marked change to a packing member can occur when its unmarked coefficient vanishes. There is no estimate in Small (1) for the ratio to that member. The following argument avoids a factorization through the full unmarked ket.

At fixed terminal links and tags, after removing the field-independent mixed scalar, write the remaining marked expression in the form
$$
 T\,E_H\!\left(e^{R(\alpha,\beta)}
      \sum_{F\ {\rm admissible}}\chi_F\prod_{i\in F}
                    K_i(\alpha,\beta)\right)v .
$$
Here $T$ contains the compensated unmarked factors outside the displayed algebra. Take the union of all decorated alternatives, inserting zeros for absent coefficients. Keep each actual disjointness, exact assigned-flag union, negative test and branch in $\chi_F$, with $|\chi_F|\le1$. Multiple alternatives are distinct members. Use the original source order and total even coefficients before evaluation. Assume a submultiplicative majorant for products dominating the evaluated operator norm, and write $R_c,K_{i,c}$ for coefficients $c=0,1,2,12$. Define
$$
 W_c=\|R_c\|+\sum_i\|K_{i,c}\|,\qquad
 E_0=|T|\,\|v\|e^{W_0}.
$$
If the unmarked absolute estimate gives $E_0\le e^{MV}$ and
$W_{12}\le P_c\varepsilon,\ W_1\le P_1\varepsilon,\ W_2\le P_2$,
the remaining mixed ket $h_{12}$ satisfies
$$
 \|h_{12}\|\le E_0(W_{12}+W_1 W_2)
       \le e^{MV}(P_c+P_1P_2)\varepsilon.                     \tag{3}
$$
Indeed the mixed coefficient either selects one mixed member or two ordered single members. For the packing the latter indices must be distinct. After taking individual majorants, dropping restrictions on the other members costs at most $\prod_i(1+\|K_{i,0}\|)\le e^{\sum_i\|K_{i,0}\|}$. In the regular exponential the choice of one occurrence changes $1/k!$ to $1/(k-1)!$ and the choice of two ordered occurrences gives $1/(k-2)!$. The two possibilities with one member in each factor give the two cross terms in $W_1W_2$. This proves (3), including zero readings, by absolute summation. It is the degree-two form of the majorant in Small 69–95 and Density 53–88. An estimate only on the norm of the already summed empty ket would not justify the premise on $E_0$.

**Allowing the regular exponent to depend on the packing.** In the same calculation move $e^{R_F}$ inside the sum when the admissible packing $F$ excludes regular components on $D(F)$. It suffices to have common bounds $r_c\ge\sup_F\|R_{F,c}\|$ and to use $W_c=r_c+\sum_i\|K_{i,c}\|$. For each fixed packing the regular exponential has bounds $e^{r_0}$, $e^{r_0}r_j$ and $e^{r_0}(r_{12}+r_1r_2)$ in the empty, single and mixed degrees. Apply these before summing the other factors. The same product expansion proves (3). REGULAR §5 supplies these uniform regular bounds when the dependence is deletion from the common gas, keeping the complete support records. This removes an apparent price proportional to the total excluded volume in the marked bounds. Dependence that changes the integrated activities themselves must be controlled separately.

Let $h_0$ be the actual empty ket, $\Omega$ the unit bra vector, and $S$ the extracted numerical mixed scalar with $|S|\le K_s\varepsilon$. After the prescribed degree-one subtractions there are no surviving single numerical scalars. If any are retained in a different calculation their products and cross terms must be included explicitly. The coefficient identity is then
$$
 e^{-u_0}J=S D_{i,N}+\int\langle\Omega,h_{12}\rangle\,d\nu,
 \qquad D_{i,N}=\int\langle\Omega,h_0\rangle\,d\nu .
$$
On the reference probability space (3) gives, for the selected bound,
$$
 |J/Z|\le \left[K_s+2(P_c+P_1P_2)e^{bV}\right]\varepsilon.       \tag{4}
$$
With (2), replace $b$ by the loss in (2) and omit 2. If the absolute majorant needs $M'=M+\Delta$, increase $b$ by the same $\Delta$ to keep the floor fixed. The numerical scalar cancels against the same integrated vacuum. A bounded function of raw coarse links instead has a normalized expectation bounded by its supremum. It does not generally cancel as a constant. No positivity of individual packing terms was used.

**Using the existing integral lemma.** The vector estimate (3) can also be fed directly into Sprint22CompensatedPair 49–71, whose action has only a norm hypothesis. To retain the exact constant, set $R=e^{MV}$, $P=P_c+P_1P_2$, use $H\oplus\mathbb C$ with its Hilbert norm, and put
$$
  \Omega'=(\Omega,0),\quad
  k'(x)=\left(h_0(x),\sqrt{R^2-\|h_0(x)\|^2}\right),\quad
  A_x w= R^{-2}\langle k'(x),w\rangle\,(h_{12}(x),0),
$$
using the convention linear in the second argument. The empty case of the absolute majorant gives $\|h_0(x)\|\le R$ almost everywhere. Hence $\|k'\|=R$, $A_x k'=(h_{12},0)$, and $\|A_x w\|\le P\varepsilon\|w\|$ there. Define arbitrary bounded values on exceptional null sets. The two scalar integrands agree almost everywhere with the original ones, so their integrability suffices. This is a Hilbert space representation of the already proved vector bound, including the case $h_0=0$. It needs neither a lower bound on $\|h_0\|$ nor a change of the physical denominator. It supplies no spatial locality for $A_x$ and is used only after the period sums, without asserting the operator row hypothesis of Sprint22PeriodEstimate.

## 3. Where the tilted probability identity can be repaired

There is a useful extra conclusion for **raw coarse links after all tags have been averaged**. Let $N\ge1$, take the last auxiliary blocking step, and put $\theta=\beta_1\kappa_{\rm block}\ge0$. Here $\kappa_{\rm block}$ is the noise stiffness in Density (3). Use the empty substitution, the unmarked positive integrated law, and the normalized sampler of Small 97–106, Density 110–142 and Buffer 77–86. Given the incoming history and the predictor choices, the output bonds have independent probability-Haar densities
$$
 k_b(U_b)=Z_\theta^{-1}\exp[-\theta s(U_bQ_b^{-1})],\qquad
 e^{-2\theta}\le k_b\le e^{2\theta}.
$$
This follows from $0\le s\le2$ and $e^{-2\theta}\le Z_\theta\le1$. The empty bra is unchanged by the wave and the substitution. The incoming mixing measure is the normalized microscopic nonnegative vacuum weight followed by the preceding probability kernels and the actual choice law. Forbidden choices can have probability zero. There is no requirement of a lower bound on each choice likelihood.

For any subset $E$ of output bonds the marginal density lies between $e^{-2\theta |E|}$ and $e^{2\theta |E|}$. The same is true conditionally on complementary raw bonds, since multiplying the mixing measure by their joint likelihood and renormalizing it still gives a probability. These constants are local for fixed $|E|$ on the fitted band $\beta_1\le2x_1$ of Trajectory 117–139,229–238 and Components (1). For the full set this gives
$$
 e^{-8\theta V}D_{i,N}\le p(U)\le e^{8\theta V}D_{i,N},
 \qquad p(U)=\int\langle\Omega,h_0(U,\xi)\rangle\,d\nu_U(\xi)
$$
for a version of the compensated marginal. Here $d\nu=dU\,d\nu_U$ is disintegrated over raw output links with the actual reference tags. In particular if $a(U)=\int\|h_0(U,\xi)\|\,d\nu_U(\xi)$, one obtains the identity below.
$$
 \frac{\int\|h_0\|\,d\nu}{D_{i,N}}
     =\int \frac{a(U)}{p(U)}\ \frac{p(U)\,dU}{D_{i,N}} .
$$
The division is after tag averaging. The argument does not prove positivity on each tag branch or at the unblocked microscopic links. It supplies neither a pointwise ratio of the original tagged ket nor a volume-independent bound on the displayed expectation.

## 4. Keeping all the onsets

Sprint22SelectedCutoffs 61–62 assumes an estimate at **every** selected index where the floor happens to hold. A proof valid only eventually for each period needs a small additional step. Let $G_i(j)$ include the floor, all independent estimate onsets, and the requested geometry at $N_j$. Suppose each $G_i$ holds eventually and the estimate holds on it. Taking $\varepsilon$ in (4) to be a rate tending to zero gives convergence for each fixed retained period by eventual domination. For each $k$, intersect $G_i(j)$ and the error conditions $|\omega_i(N_j)|\le e^{-k}$ for $i\le k$. There is a finite threshold $a_k$ for this intersection. Set $j_k=k+\sum_{l=0}^k a_l$. Then $j_k$ increases strictly and the conditions hold for **every** $j\ge j_k$ and $i\le k$. This is precisely the use of `prefix_selection` at lines 31–50. An exponential rate needs $N_j(-\log\rho)\ge bV+w$ to pay $e^{-w}$. For $x_{N_j}^{-1/4}$ use $\log x_{N_j}\ge 4(bV+w)$ for the same margin. Neither numerical inequality replaces membership in the selected sequence or any independent onset.

## 5. A sufficient local estimate with tails

Here is a precise replacement for the parenthesis about localized operators in Candidate 186. This applies only in the operator setting of Sprint22TerminalRows. Assume the actual shell sums $A_n$ are local in boxes $B_n$ enlarged by $O(1+n)$, including their dependence on the links and tags. Take nested boxes. Require the class of admissible tests on $B_{\max(n,m)}$ to contain the measurable shell sums and the ordered products of the two shell sums, including the phase, after normalization by their nonzero supremum norms. Omit zero terms. Assume the corresponding norm of the normalized integrated functional on tests of unit supremum norm is at most
$$
 U(1+n)^j e^{\xi n}\quad\text{on } B_n,
 \qquad j\ge0,\quad 0\le\xi<2 .
$$
Then the terminal contribution is $O(\varepsilon)$ uniformly in period whenever these constants and the three row bounds are uniform. Indeed sum the operators within each shell before taking the essential supremum. The mesh count and the rooted bound of Sprint22LocalizedCover give
$$
 \|A_n\|_\infty\le C_0 E(1+n)^8e^{-2n}
$$
with $C_0=[2(B+C)+1]^4n_0^4$ and $E=K_c\varepsilon,K_1\varepsilon,K_2$ respectively. For the ordered product use $(1+\max(n,m))^j\le(1+n)^j(1+m)^j$ and $e^{\xi\max(n,m)}\le e^{\xi(n+m)}$. The single sum and double sum converge by comparison with a polynomial times a decaying geometric series. At each finite experiment exchange with the integral by the absolute ket bound and the nonzero integrated divisor. A bound on a single fixed box leaves these enlargements untreated. The root localization predicate alone does not assert locality of the operator, particularly after a projection. No such local estimate is assumed for the vector argument of §2.
