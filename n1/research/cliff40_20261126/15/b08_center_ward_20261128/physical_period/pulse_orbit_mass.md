# A center-invariant Ward mass construction at every physical period

Issue [149](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/149), Wilson–Majorana B08.3, input `f3d6f009d18e08076d9400348438d0d96288755c`. At every $3\mid N$, $N\ge36$, set $t=N/3$, $V=N^4$, $\beta=4\log N$. Each history is drawn independently with its original Wilson and oriented Majorana weights.

For every prescribed bare mass $|m_*|\le1/2592$, one can choose a single gauge-, translation- and center-invariant open event with positive Haar measure on which the physical ratio has a simple zero **exactly** at $m_*$. There is also one explicit pulse-amplitude prescription, independent of $N$, on which the mass ratio at bare mass zero goes to zero in physical units. Both statements concern conditional integrals. B08.3 also accepts an unrestricted controlled residual; the contributions outside these events remain unknown.

### Three temporal layers in one fundamental field

Use spatial frequency $p=2\pi/3$, $s=1+\cos p=1/2$ and $\varepsilon=2^{-100N}$. Put a static Cartan link in direction 2 whose angle increases by $\arcsin[\varepsilon\sin(pj)]$ in spatial direction 1. At time layer $l$, put a temporal Cartan link whose angle increases by $\arcsin[\varepsilon v_l\sin(pj)]$ in spatial direction 3. The links are $\exp[-i\sigma_3\phi]$ with zero initial angle in both sequences. Each three increments sum to zero. All other links are identity. Take $v_0=v_{t+2}=1$, $v_{t-2}=b$, and zero elsewhere. The parameter $b\in[0,1]$ specifies the field and is fixed under mass differentiation.

After its four elementary leaves are combined, the electric clover is a fixed spatial sine profile times $(v_l+v_{l-1})/2$. Its spatial mean square for a unit temporal factor is $s\varepsilon^2$. On time averaging the two temporal factors their correlations at lags $t-1,t,t+1$ are exactly $b/(4N),0,1/(4N)$: only the layers separated by $t-2$ and $t+2$ contribute. The magnetic clover has the same spatial mean square in the independent direction 1. Mixed-plane terms vanish on complete translation averaging. Both clovers are in neutral adjoint color and have the free thermal propagator. An invariant event permits the complete spacetime average of the original point-source integrals in each history. [Thermal spin contractions](../ward_gram.md) · [Independent calculation](../reviews/pulse_orbit_mass.md)

Write $a=2+m-\cos p$, $c=(a^2+1+\sin^2p)/(2a)$, $E=\log(c+\sqrt{c^2-1})$, $q=e^{-E}$, $y=q^{-1}-q$ and $k=[ay(1+q^N)]^{-1}$. The antiperiodic images at separation $u$ give $J_u=k(q^u-q^{N-u})$ and $C_u=k(q^u+q^{N-u})$. In units of $\varepsilon^2$ the magnetic part of the centered supercurrent, the mixing row, and the complete mass row are
$$
\begin{aligned}
S+T&=(-s y^2 J_t,-2s(a-c)y C_t),\\
T&=\frac{s}{4N}\big(-y(C_{t+1}-bC_{t-1}),\;2(a-c)(J_{t+1}-bJ_{t-1})\big),\\
C&=(4s(a-c)J_t,2sy C_t).
\end{aligned}
$$
For this representative the normalized numerator divided by $\varepsilon^4$ therefore equals
$$
P=A(R-b),\quad
A=\frac{s^2(a-c)q^{2t-1}(1+q^{2t+2})}{Na^2(1+q^N)^2},\quad
R=\frac{q^2+q^{2t}}{1+q^{2t+2}}
=\frac{\cosh[(t-1)E]}{\cosh[(t+1)E]} .
$$
Below, $P$ and $\delta$ denote the physical numerator and determinant in these same units after division by the two equal field vacua. At $b=R$ the determinant in the original order $C_1 T_2-C_2 T_1$ is
$$
\delta=\frac{2s^2\sin^2p}{N}\,k^2 q^{3t-1}
\frac{(1-q^{2t})(1-q^4)}{1+q^{2t+2}}>0 .
$$
The original Pfaffian has positive orientation on the cap by the perturbation from the gapped flat thermal field. It is constant on every center lift. [Direct rational check at periods 36, 39 and 48](check_pulse_orbit.py)

The inequalities $1/4<q<1/2$, $a-c>1/3$, $E'>1/8$ hold on the cap. Since $(t-1)\tanh[(t-1)E]-(t+1)\tanh[(t+1)E]<-2\tanh[(t+1)E]<-1$, one has $-R'>1/128$. Directly $A>2^{-9}q^{2t}/N$ and $|A'/A|<5N$. The displayed determinant at $b=R$ exceeds $2^{-12}q^{3t}/N$. The three row formulas give $|\partial_b\delta|<2^8 q^{2t}/N$ using $k<1$, $y<4$ and $a-c<2$. Thus on the strip $|b-R|\le2^{-28}q^t$ the determinant exceeds $2^{-13}q^{3t}/N$, the fixed-$b$ mass derivative is below $-A/256$, and the numerator at the two strip ends has opposite signs with margins exceeding $2^{-37}q^{3t}/N$.

### Every fundamental lift with its Wilson weight

At zero pulse amplitude write $\xi_f$ for the product of link signs around the plaquette $f$, and $\kappa$ for its common Wilson mean. The set of negative relative faces has incidence-even parity on every cube and is an exact binary two-cochain. Its relative Wilson price is $N^{-8}$ per face. The probability that a given face is negative is at most $N^{-8}(1+N^{-8})^{6V}<2N^{-8}$ by summing over all remaining subsets. In particular $\kappa>1/2$. If two leaves belong to a source and its separated sink, independently sampling two complete center configurations and interchanging their common connected component around one leaf gives
$$
\left|\mathbb E(\xi_f\xi_g)-\kappa^2\right|
\le(240N^{-8})^{t-1} .
$$
The components use adjacency of faces sharing a cube. A connected set joining the two leaf centers has at least $t-1$ faces. A closed nonexact difference cochain has at least $N^2$ faces by its parallel two-torus periods. All smaller components disjoint from the other leaf can therefore be interchanged while preserving both exactness constraints and the product weight. [Two-replica counting proof](../reviews/center_covariance.md)

At finite amplitude the total change of any center lift's fundamental plaquette energy from its flat reference is at most $2V\varepsilon^2$. Thus the relative change of its normalized Wilson probability is bounded by $e^{4\beta V\varepsilon^2}-1<64N^5\varepsilon^2$. On any individual lift every fundamental leaf of either clover acquires precisely its own $\xi_f$. Its signed Cartan sine divided by $\varepsilon$ is bounded by one. In all lifts the neutral propagator stays exactly free. Hence the entire change in each leaf-pair multiplier relative to $\kappa^2$ is bounded by
$$
\Delta=(240N^{-8})^{t-1}+64N^5\varepsilon^2 .
$$
For each component of a reduced one-history row or its first mass derivative in $\varepsilon^2$ units, the absolute sum over the uncombined leaf pairs is at most $2^{12}N^5$. Indeed there are at most two source and two sink planes, four leaves per plane, two centered sinks and four spin traces, with a unitary spin matrix per term. The source average has total weight one, the sink has $N^3$ sites and the neutral inverse and its square have norms bounded by $N$ and $N^2$. Thus each row differs from $\kappa^2$ times its reference value by at most $2^{12}N^5\Delta$, also after mass differentiation. By expanding both independent history products, each of $P,\delta,\partial_mP$ differs from $\kappa^4$ times its reference by at most
$$
2^{30}N^{10}\Delta < 2^{-50}4^{-4t}/N .
$$
Here $240/N^8<2^{-32}(36/N)^8$, $36^{11}<2^{57}$ and $t\ge12$. The term containing $\varepsilon^2$ uses $N^{16}\le2^{4N}$. In particular these errors are smaller than all three strip margins after multiplication by $\kappa^4$.

Fix the target mass first. The two end values of $b$ bracket zero on the actual center-summed orbit, the determinant stays positive and the fixed-field derivative stays negative throughout the strip. Take an invariant tube about each orbit as $b$ varies. One explicit way to ensure continuity is to use a common radius and the product bi-invariant Riemannian distance to the compact orbit. Its distance function changes uniformly with $b$ and each positive-radius level has zero Haar measure: outside the closed orbit the distance is Lipschitz with gradient of norm one almost everywhere, which excludes level sets of positive measure. Integrals thus vary continuously by dominated convergence. On the compact family the group-averaged Wilson-weighted raw rows, vacuum and mass derivatives are uniformly continuous and the averaged Wilson density and vacuum have positive minima. Dividing by the tube's Wilson-Haar volume gives convergence to the respective orbit integrals uniformly in $b$ and in a compact mass neighborhood. Choose one sufficiently small radius preserving the three strip margins. Continuity gives $b$ inside the strip where that fixed open event has its exact target zero. Its indicator and all bare weights remain fixed during differentiation. [Orbit integration and valuation of the Wilson lifts](physical_mass_transversality.md)

### A common mass prescription across cutoffs

At bare mass zero write $q_0=(8-\sqrt{39})/5$. Use $b=q_0^2$ at every period. For the fundamental representative the exact ratio and the nearby regular mass $m_N$ satisfy
$$
\left.\frac{P}{\delta}\right|_{m=0}
=\frac{468 q_0^t}{125+395q_0^t},\qquad
0<m_N<128q_0^{2t}.
$$
Indeed $R(0)-q_0^2=q_0^{2t}(1-q_0^4)/(1+q_0^{2t+2})$ and $-R'>1/128$. At $b=q_0^2$ the determinant exceeds $2^{-12}q_0^{3t}/N$ directly: in $J_{t+1}-bJ_{t-1}$ the forward image cancels, and $C_{t+1}-bC_{t-1}$ is its negative. Substitution leaves the positive factor $4\sin^2p+[y^2+4(a-c)^2]q_0^t$. The center errors just bounded, with $4^{-4t}<q_0^{4t}$, give $|P/\delta|<8q_0^t$ and $\delta>0$ on the whole center orbit at zero mass. Choose sufficiently small positive radii at each cutoff. On these center-, translation- and gauge-invariant Haar events the original ratio then satisfies
$$
N\left|P/\widehat\delta\right| < 9N q_0^{N/3}\longrightarrow0 .
$$
The denominator can also vanish on this same trajectory. For $b=q_0^2$, the [independent calculation](../reviews/pulse_orbit_mass.md) gives a first-scale numerator zero and a distinct second-scale pole. The normalized masses of these roots converge to $208/15$ in units of $q_0^{2t}$ and $1040/237$ in units of $q_0^t$, respectively. At the latter scale the numerator is strictly negative in a neighborhood of the limiting rescaled pole. The all-center error above divided by $q_0^{4t}/N$ tends to zero, since $q_0>1/4$; the center probabilities have $\kappa\to1$. The two opposite signs bracketing each simple limiting crossing persist. At each period the tube radius can be decreased so the normalized numerical error is at most $2^{-50}4^{-4t}/N$ as well. These roots and the residual at zero then coexist on the same sequence of open events.

The events may also retain any fixed finite word of the recovered high-frequency October plaquette observations: the relative likelihood error is uniform over inputs, and can be made arbitrarily small before or after fixing the tubes. For a fixed tube this bounds errors in the normalized two-history integrals and their derivatives since its Pfaffians are uniformly positive. For the exact-target assertion use a single sufficiently small error on the compact $b$ strip before the intermediate-value step. [October terminal-noise bound](../reviews/october_class_bits.md)

Integrating over the complement of these events is the missing step for the score. No lower bound on their probability under the full physical law is used.
