# The bare coupling and the original vacuum energy

## Two real temperatures

Use the Wilson deficit $D=6n^4-\mathrm{action}$ of [the action estimate](ACTION.md), on either original vacuum. For the nonnegative weight $W(\beta)$ write $Z(\beta)$ for its integral and $m(\beta)$ for the mean of $D$. These are [TiltLaw.Z and TiltLaw.average](TiltLaw.lean). The parameter $\beta$ here is $4/g^2$. The fermion mass is zero.

For every real $t$ the weight satisfies

$$e^{-tD}W(\beta)=e^{-6tn^4}W(\beta+t).$$

Integrate $1-t(D-m(\beta))\le e^{-t(D-m(\beta))}$, then apply the same inequality at $\beta+t$ with increment $-t$. At nonnegative endpoints this yields [the two tangents](SlopeChange.lean)

$$
1\le e^{t(m(\beta)-6n^4)}\frac{Z(\beta+t)}{Z(\beta)}
\le e^{t(m(\beta)-m(\beta+t))}.
$$

In particular $m$ is decreasing in the weak sense. For $0\le h\le\beta$ put $A=h[m(\beta-h)-m(\beta+h)]$. Both centered exponential moments at $\pm h$ are at most $e^A$.

## Almost every parameter, with the same cutoffs

Let $x$ vary in the closed interval of a [CouplingFamily](../../lattice_gap_statement_20261229/LatticeGap/Final.lean), at one period and cutoff. Write $\beta(x)$ for the bare coupling, $c>0$ for its lower increment bound and $\beta_{\rm lo}$ for its value at the left endpoint. The [averaging argument](DropIntegral.lean) shifts $x$ by $2h/c$ and extends the decreasing function by zero to the right. For $h\le\beta_{\rm lo}$ this gives

$$
\int A(\beta(x),h)\,dx \le \frac{2h^2}{c}\,m(\beta_{\rm lo}-h).
$$

Take any predetermined sequence of cutoffs tending to infinity, indexed by $j$. At each fixed period let

$$
h_j=\frac{u_j\sqrt{\beta_{\rm lo}}}{n^2},\qquad
0\le u_j\le\tfrac12\ \text{eventually},\qquad
\sum_{\substack{j\ge0\\\mathrm{cutoffs}}}u_j^2<\infty.
$$

Eventually $\beta_{\rm lo}\ge2$, $\beta_{\rm lo}\le n^2$ and $h_j\le \beta_{\rm lo}/2$. By [physical_range](ThermalMean.lean) the integral above is at most $4Cu_j^2/c$. [Vanishing](ChangeAlmost.lean) and [selected_windows](RunningWindow.lean) give one full-measure set for both vacua at every fixed period. For every $0<\varepsilon\le1/2$, eventually $32A\le\varepsilon^2$.

For an allowed $\beta=\beta(x)$ let $\langle\cdot\rangle$ denote expectation at $\beta$ and set $M_z=e^{-z(D-m(\beta))}$. For all $|z|\le h_j/2$, [Stable](StableWindow.lean) and [Physical](PhysicalWindow.lean) give

$$
\begin{aligned}
h_j^2\langle(D-m(\beta))^2\rangle &\le\varepsilon^2,\\
\langle|M_z-1|^2\rangle &\le\varepsilon^2,\\
\left|e^{z(m(\beta)-6n^4)}\frac{Z(\beta+z)}{Z(\beta)}-1\right| &\le\varepsilon,\qquad Z(\beta+z)\ne0,\\
\left|\frac{\langle F M_z\rangle}{\langle M_z\rangle}-\langle F\rangle\right|
&\le4\varepsilon
\quad (F\ \text{continuous},\ |F|\le1).
\end{aligned}
$$

The full cutoff sequence admits $u_j=1/(j+1)$. Given any prescribed real sequence $R_j$, [wide_disk](WideDisk.lean) instead chooses a strictly increasing sequence before choosing $x$, so the disk includes $|z|\le |R_j|/n^2$ eventually at each fixed period. [joint_cut](UniformCut.lean) imposes the required lower bound on the running coupling at periods $i\le j$. The onset of stability can depend on $i,x,\varepsilon$. This is a bare-coupling disk. The fixed-power disk in the mass remains open.

## The energy in physical units

For $|t|\le h_j/2$, applying $v^2e^v\le2(e^v-1)^2$ at both real endpoints gives [tilted_second](SecondBound.lean)

$$h_j^2\langle(D-m(\beta))^2 M_t\rangle\le16\varepsilon^2.$$

Subtract the centered first moment at $t=0$, use $|e^v-1|\le |v|(e^v+1)$ and divide by $\langle M_t\rangle\ge1$. [response_bound](ResponseIntegral.lean) gives

$$h_j^2 |m(\beta+t)-m(\beta)|\le17\varepsilon^2 |t|.$$

Write $r=Z_{\rm P}/Z_{\rm A}$ on the *same* lattice and $L=\log r$. The [original derivative](PhysicalEnergy.lean) is $L'=m_{\rm A}-m_{\rm P}$. For $0<|t|\le\min(h_j/2,h_j^2)$, [region_of](ResponseTest.lean) gives

$$
\max\left(
 \left|\frac{L(\beta+t)-L(\beta)}t-L'(\beta)\right|,
 \left|L'(\beta+t)-L'(\beta)\right|
\right)\le34\varepsilon^2.
$$

The uncentered ratio satisfies $|L(\beta+t)-L(\beta)|\le4Cu_j^2$ by [pressure_all](PressureAnchor.lean), eventually throughout the closed parameter interval. Thus a positive finite cutoff limit of $r$ is unchanged by any such shift.

[physical_choice](EnergyCriterion.lean) uses the original factor $-3/(4\pi^2\ell^4)$ for physical side $\ell$. Given $R_j$, a common increasing cutoff sequence works for almost every $x$ and every further increasing selection of periods. For each retained period, choose any nonzero steps eventually bounded by $|R_j|/n^4$. The exact condition [Energy.Choice](../../lattice_gap_dag_20261229/LatticeDag/Energy.lean) is equivalent to using the two-value estimate

$$-\frac{3}{4\pi^2\ell^4}\frac{L(\beta+t)-L(\beta)}t$$

in place of the energy. [shifted_choice](ShiftedChoice.lean) proves the entire condition invariant on trajectories with the same lattices and physical sides whose coupling changes obey that bound, including zero changes. Neither theorem supplies the positive ratio limit or proves that the limiting energy vanishes.
