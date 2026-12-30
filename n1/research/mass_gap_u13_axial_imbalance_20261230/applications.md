# Sufficient conditions with different physical inputs

Use $V_m$, $H_m$, $Q_m$, $u$, $A$, $B$, $W$ and $h$ from the [finite criteria](criterion.md). The [unmarked two-sign estimates](binding.md) apply unless a stronger or different premise is specified. All probabilities in a comparison are at the same cutoff and with the same reference, coupling and boundary conditions.

## 1. One angle or one binary guess

At $\theta=\pi/2$, let
$$
 c_m=\operatorname{Re}F_m(i\pi/2),\qquad
 \eta_m=1-c_m=\mathbb E_{\pi_m}[1-\cos(\pi\nu/4)] .
$$
[Phase](WardImbalancePhase.lean) evaluates this real observable by the mass pair $(im,-im)$. It depends only on $\nu\bmod8$. For the proved even index it counts residues $2,6$ with weight one and $4$ with weight two. Under the separate [divisibility input](../overlap_adjoint_20261205/nonabelian_center_index.md) the [exact loss](WardImbalanceLoss.lean) is
$$
 \eta_m=2\pi_m(\nu\equiv4\bmod8).
$$
Higher multiples of eight make no contribution. On their own these observations cannot bound $V_m$.

With the four real tests at $m$ and this angle at $M$, [Scale](WardImbalanceScale.lean) gives
$$
 e^{-L}\le c_M^2\quad\Longrightarrow\quad
 1+h^2 V_m/8\le \exp\{u(L+2D)+4E\}.
$$
It suffices to bound $|c_M|$ away from zero. For instance $\eta_M\le1/2$ gives $L=3$, as does $\pi_M(\nu\ne0)\le1/4$ by [Floor](WardImbalanceFloor.lean). The probe need not be in the small-error regime for this argument.

At the **same** mass take $u=1$, $D=E$. Then $Q_m(h)c_m^2\le e^{6E}$. If $E\le1/12$ and $\eta_m\le1/2$, the [same-mass inequality](WardImbalanceEqual.lean) is
$$
 h^2 V_m\le32(12E+2\eta_m).
$$
Indeed $c_m^2\ge1/4$ and $1-c_m^2\le2\eta_m$. Thus one needs a rate at $m$ in this version.

For a common integrable gauge read $g$ in $[0,1]$ write $\ell=(1-\cos(\pi\nu/4))/2$. If $\mathbb E_M g\le\mathbb E_0 g+T$, [Tracking](WardImbalanceTracking.lean) gives
$$
 \eta_M/2\le
    \mathbb E_M(\ell-g)_++\mathbb E_0(g-\ell)_+ + T .             \tag{10}
$$
Under $\pi_0$ the true index vanishes almost surely. For a binary read and index divisible by four the errors are precisely misses of residue 4 at $M$ and false alarms at zero. A budget of $1/4$ on the right suffices by [Coarse](WardImbalanceCoarse.lean). For a fixed admitted gauge-only observation, the [even retained comparison](../post100_actual_physical_source62_20261230/U13/U05-U10-actual-fixed-level-even-empty-positive-mass-quadratic-Borel-and-index-mismatch-receiver-dec30.md) costs $O(\kappa^2)$ at the probe if its stated estimates hold there. Choose the constant $\kappa$ accordingly. At $m$, (10) with $M$ replaced by $m$ requires the sum to be $O(u)$ for the desired rate.

## 2. Any fixed positive success probability

For a common record with a guess $T$ taking values in a deterministic list $S$,
$$
 \mathbb P_M(T=\nu)\le\pi_M(\nu\in S).
$$
[Agreement](WardImbalanceAgreement.lean) proves this on the original link law and also for an arbitrary integrable lower bound on the indicator. That version takes a conditional success probability after integrating any actual auxiliary draws. No regularity of the guess is needed beyond measurability and the displayed integrability. A fixed lower success probability on sets of bounded cardinality now invokes [Tail](WardImbalanceTail.lean). The same argument handles $|T-\nu|\le K$ for fixed $K$ by enlarging the list. It is enough that a bounded list covers the guess on the successful event of fixed probability. No accuracy requirement is imposed on its complement.

One can also allow **unbounded output range** under an extra hypothesis on the record. This extension is a written argument. For a record $Y$ assume the original signed empty vector measure in (7) of [Binding](binding.md) has the *same* scalar, with the compensated $G_z(dY)$ of uniformly bounded total variation on the probe circle. The scalar diagonal $G_0(\text{all})$ is bounded away from zero. This holds on a fixed retained record only to the extent that the whole signed vector estimate of source 64 is available. It cannot be inferred for an arbitrary microscopic observation. For each angle define
$$
 \Lambda_\theta(dY)=\mathbb E_M[{\bf1}_{Y\in dY}e^{i\theta\nu/2}].
$$
Reality of the reference gives $\Lambda_{-\theta}=\overline{\Lambda_\theta}$. Taking the geometric mean of the two norm bounds cancels both imaginary quadratic parts as in (4). Thus
$$
 \|\Lambda_\theta\|_{\rm TV}\le C e^{-d(\theta)W}.
$$
For **any** measurable integer guess $a(Y)$ the rotated expectation is bounded by this same expression. The multiplier $e^{-i\theta a(Y)/2}$ has modulus one, so there is no sum over its range. The kernel argument applies directly to $\nu-a(Y)$. Any fixed lower success probability again gives $W=O(1)$ from above. A randomized rule conditional on $Y$ is allowed by averaging its unit-modulus multiplier.

There is a quantitative version when the entire circle estimate holds. Fourier inversion for the integer $\nu/2$ yields for $W\ge1$
$$
 \mathbb P_M(T=\nu)\le \frac{C}{2\pi}\int_{-\pi}^{\pi}
              e^{-2W\sin^2\theta}\,d\theta\le C' W^{-1/2}.
$$
For odd guesses assign zero success and apply the integral only on even guesses. The last inequality follows by folding to $[0,\pi/2]$ and using $\sin x\ge2x/\pi$. For lists of at most $J$ guesses the right side gains at most $J$. This uses a **marked** vector estimate in contrast to the finite-range argument above, which uses only the unmarked one.

## 3. A short-distance exclusion at the probe

Here is a direct use of the [strong-face estimate of source 65](../post100_actual_physical_source65_20261230/U13/U10-U13-actual-strong-face-tilt-enlarged-signed-mass-disk-index-variance-weighted-tail-source-dec30.md) under that source's actual mixed recurrence, including its owner hypotheses. Its estimate on the entire enlarged disk for a polynomial deterministic roster $B$ gives at $M$
$$
 \mathbb E_M e^{(15/16)z_W U_B}\le 1+C\eta_N,\qquad
 \pi_M(U_B\ge16)\le(1+C\eta_N)e^{-15 z_W}.
$$
Use the real diagonal of the whole-disk estimate, without differentiating at a physical small parameter. The fixed $\kappa$ must lie in that same disk. The original $z_W/\log(1/a_N)\to3/\pi^2$ and one union over $O(a_N^{-4})$ centers give $O(a_N^\gamma)$ for any $0<\gamma<45/\pi^2-4$. A missing-shell certificate at a larger fixed threshold can be treated with the same inequality. This removes the [certified compact surgeries](../post100_actual_physical_source65_20261230/D01/U10-actual-cubical-compact-index-surgery-all-rank-variance-weighted-exclusion-dec30.md) from any fixed positive probability budget. It says nothing by itself about all repair jumps, extended carriers or later levels. In particular no event of positive agreement has been deduced.

## 4. One positive overlap of two massive gauge laws

A different sufficient condition needs no topological estimator. Use the original [positive product formula](../mass_gap_d01_vanishing_sea_mass_20261229/source.md) with every singular height repeated by complex multiplicity. Choose fixed $0<r<1$ and auxiliary masses $M_\pm=M\sqrt{1\pm r}$ in the same disk. Put
$$
 y_i=\frac{M^2(1-c_i^2)}{c_i^2+M^2(1-c_i^2)},\qquad
 T=\sum_i y_i^2 .
$$
All $0\le y_i\le1$ and $T\ge\dim\ker D\ge|\nu|$. The Hellinger affinity $\mathcal A$ of the two **full microscopic** normalized positive gauge laws satisfies
$$
 \mathcal A=\int\sqrt{d\pi_{M_-}d\pi_{M_+}}
     =\frac{Z_M}{\sqrt{Z_{M_-}Z_{M_+}}}\,
        \mathbb E_M\prod_i(1-r^2 y_i^2)^{1/8}.                   \tag{11}
$$
Indeed each endpoint squared height is the central one times $1\pm r y_i$. A zero mode also satisfies the formula. Since $(M_-^2+M_+^2)/2=M^2$, every quadratic scalar cancels in the partition prefactor. Its upper and lower bounds by positive constants follow from (7)–(8) on the three real diagonals alone.

Using $-x/(1-r^2)\le\log(1-x)\le-x$ for $0\le x\le r^2$, the product in (11) lies between $e^{-r^2 T/(8(1-r^2))}$ and $e^{-r^2 T/8}$. Consequently $\inf_N\mathcal A>0$ is equivalent to **some fixed positive probability** of $T\le C$ for some finite $C$ at the probe, along the same late trajectory. For necessity split the upper exponential expectation at any large fixed $C$. Sufficiency follows from the lower exponential on that event. Such a probability implies the window condition, hence the physical conclusion with the signed inputs. Since $1-d_{\rm TV}\le\mathcal A$ in the probability-distance convention, a full microscopic coupling of the two masses agreeing with any fixed positive probability also suffices. A comparison of coarse marginals alone cannot be used in (11).

This last condition can be stronger than the bounded-index condition because $T$ also counts balanced low modes. None of the results here postulates that the full microscopic overlap is already controlled.

## 5. A fourth-moment alternative

Independently of the signed disk, set $p=\pi_m(\nu\ne0)$. If $p\le1/6$ and $\mathbb E_m\nu^4\le3V_m^2+16V_m+E$ with $E\ge0$, then [Tangent](WardImbalanceTangent.lean) gives $V_m\le32p+E/8$. To see the absorption apply $2L\nu^2\le\nu^4+L^2{\bf1}_{\nu\ne0}$ at $L=3V_m+16$. This route needs its own fourth-moment input. The probe argument above has none.
