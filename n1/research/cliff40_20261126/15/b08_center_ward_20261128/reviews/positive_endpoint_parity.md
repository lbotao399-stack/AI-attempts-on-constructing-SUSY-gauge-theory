# The odd thermal sector and its lowest energy at the positive bare endpoint

Issue 149, B08.3, Wilson–Majorana. Li Botao, human operator. Independent calculation by OpenAI Codex on `804ab6ceaaaacd03b8ef34f9f285792db770425d`. Use the original spatial $N^3$ torus, temporal period $n$, fixed bare endpoint $m=1/2592$, and positive physical transfer $T$. Let $\Pi_-$ project onto odd fermion parity. Put $M=\log(1+m)$, $q=(1+m)^{-1}$, and $p_-(n)=\operatorname{Tr}(\Pi_- T^n)/\operatorname{Tr}T^n$. On the physical logarithmic family $g^2=K/\log N$, $K>0$, for every choice of temporal extents $n\ge N$,

$$
 \frac1n\log p_-(n)\longrightarrow-M ,\qquad
 \log\frac{\|T|_{\rm even}\|}{\|T|_{\rm odd}\|}\longrightarrow M .                        \tag{1}
$$

The second quantity is the difference of the lowest odd and even energies in fine transfer units. At **every** spatial volume and coupling in the transfer domain it is at least $M$. These statements concern the fixed positive bare endpoint. They do not assume propagation at a critical bare mass.

## The two temporal spin closures on a fixed gauge field

Write the Wilson operator as $K_m-U_t$ where $K_m=I+m+D_s$ contains only spatial hops and the diagonal, and $U_t$ is the unitary sum of the forward and backward temporal shifts on their complementary spin projectors. Here $D_s$ is the massless spatial Wilson operator, so $\operatorname{Re}K_m\ge(1+m)I$. The two real temporal spin closures have the same $K_m$, and $\|K_m^{-1}U_t\|\le q<1$. Their oriented Pfaffians are positive at real $m>0$ on every fine field. In the log determinant expansion for their difference each traced temporal word of length below $n$ has zero winding and is independent of the spin closure. For all larger lengths $j$, the trace difference is bounded by $24nN^3q^j$. Taking half of its real part for the log Pfaffian therefore gives

$$
 \left|\log\frac{\operatorname{Pf}_{\rm P}}{\operatorname{Pf}_{\rm A}}\right|
 \le 12nN^3\sum_{j\ge n\;{\rm temporal\ hops}}q^j/j
 \le \frac{12N^3}{1-q}\,q^n .                                             \tag{2}
$$

The temporal subscripts select periodic and antiperiodic fermions, respectively, with identical spatial spin seams, action and gauge integration. The same comparison holds for $Z_{\rm P}/Z_{\rm A}$. The exact physical trace identity is $2p_-(n)=1-Z_{\rm P}/Z_{\rm A}$. Consequently $2p_-(n)\le 12N^3 q^n/(1-q)$, using $1-e^{-x}\le x$. This yields the upper in (1). At fixed spatial size and stiffness, take $n\to\infty$. The positive compact, trace-class physical transfer commutes with parity and has a top eigenvalue in each nonzero parity space. The odd fraction tends to zero exponentially; thus the even top eigenvalue exceeds the odd one, and its ratio to the odd top is at least $e^M$. The physical odd Hilbert space is nonempty, for instance by the gauge-singlet local three-gluino operator, and the injective positive transfer is nonzero there. [Spatial Wilson and complementary time shifts][block] · [Periodic closure and thermal parity][seam] · [Gauge-invariant odd operator][odd]

## The matching bound and long temporal boxes

Let $O$ denote the four-output purely magnetic clover at zero spatial momentum with spatial profile $N^{-3/2}$ and the original bare field strength. By the [exact magnetic norm identity](ordered_magnetic_norm.md), both the sum of its ordered squares and its reverse are bounded by a fixed constant, including the spatial sum: each unaveraged clover coefficient is bounded and the factor $N^{-3}$ cancels its site count. This one-slice operator is odd. The [massive Wilson–Maxwell calculation](positive_endpoint_frequency.md#the-matching-lower-rate) supplies a fixed disjoint $l$ and divided-clover spectral mass bounded below on $M<E<M+a$ at that gap, for each fixed $a>0$. Its two projected magnetic diagonal entries are strictly positive on the two momentum patches. It suffices to sum the external spin components. Here $E=\log(\lambda_i/\lambda_j)$ for an incoming eigenstate $i$ and final state $j$ of the same physical transfer, and the thermal weight divided by the partition is $w_i=\lambda_i^n/\operatorname{Tr} T^n$.

The fixed-gap limit used here is uniform for $n\ge N$ at this stiffness. The [pure-pressure comparison][pure] partitions each coordinate into intervals of length between $b$ and $2b$, $b=\lceil(\log\beta)^2\rceil$. Divide each of the three periods $N$ and the independent period $n$ in this way. Every open-box calculation, Haar normalization, Gaussian determinant and face-removal estimate is unchanged; the sums of cut boundary sizes are at most $C nN^3/b$ since each box has surface-to-volume ratio at most $C/b$. In the [bounded local-test proof][local], the comparison between the open-box and periodic exact-curl projections has squared Hilbert–Schmidt cost at most $C nN^3/b$ by the same cross-box face rank. The periodic Fourier grid has maximum spacing $2\pi/N$. Its average of the bounded curl symbol at any fixed offsets tends to the infinite-lattice integral: outside a fixed cube around the unique singularity the symbol is uniformly continuous, and the grid fraction in a cube of side $2r$ is bounded by $C(r+1/N)^4$. Let $N\to\infty$ before $r\downarrow0$. This proves the same pure log-pressure ratio and local-test log-Laplace bound per fine site on every such sequence of rectangles.

For fixed positive $m$ the [positive-mass free-energy proof][pressure] then transfers verbatim: its bound on the mean plaquette defect at each chosen site and plane follows by positivity of each orientation and translation after the total-energy inequality, and its local inverse limit follows from $mI\le\operatorname{Re}D_m$. Integrating its uniformly bounded mass derivative on fixed positive compact intervals and then taking the large-mass endpoint gives the massive free pressure in units $nN^3$. The uniform polynomial approximation of the gapped log determinant in the [endpoint argument](positive_endpoint_frequency.md#the-matching-lower-rate) gives subextensive relative entropy on these same rectangles. Applying the pure pressure secants at multipliers $1\pm z$ shows that the expected total $\beta(1-q_p)$, divided by $nN^3$, tends to $9/2$, where $q_p$ is the fundamental half-trace of one plaquette. The fixed-patch Maxwell limit separately gives a lower limiting expectation $3/4$ in each of six orientations by truncation, using $\beta(1-q_p)=\beta|\operatorname{Im}U_p|^2/(1+q_p)$ almost surely. These six lower bounds exhaust the total. The nonnegative variables converge in law to variables of that same mean, hence are uniformly integrable in each orientation. The argument uses no interchange of two unequal extents by a fermion symmetry. Thus the rooted mixed coefficient convergence and summable spatial inverse tail of the cubic proof hold for $n\ge N$. Fixed integer temporal moments, with opposite bound at $n-l$, transfer the declared positive energy band to the physical spectral measure. [Curvature secants and moment argument][entropy]

On the band $E>0$ the factor $e^{-lE}$ at the short gap is at most one. Every transition of $O$ has opposite initial and final parities. If $i$ is odd, its squared sum is bounded by $C p_-(n)$ by the column norm. If $j$ is odd, $w_i=e^{nE}w_j\le e^{n(M+a)}w_j$ and the row norm gives $C e^{n(M+a)}p_-(n)$. The bare band mass is bounded below by $c_a g^2$, so

$$
 p_-(n)\ge\frac{c_a g^2}{C(1+e^{n(M+a)})}.                           \tag{3}
$$

Together (2) and (3) prove the first assertion of (1) for any sequence $n\ge N$. At each fixed spatial $N$ the limit $-n^{-1}\log p_-(n)$ as $n\to\infty$ equals its odd/even ground-energy difference by the parity spectral theorem. Select an integer $n_N\ge N$ making the error of this statement smaller than $1/N$ at that particular spatial size and coupling. Applying the rectangle result to this sequence proves the second assertion of (1).

## Parity restriction in the actual Ward products

Place the spin seam on the longer arc between the original source and sink, away from their marked kernels. In the open-line expansion

$$
 (K_m-U_t)^{-1}=\sum_{j\ge0\;{\rm temporal\ hops}}(K_m^{-1}U_t)^jK_m^{-1}
$$

the first closure-dependent word between sheets $0$ and $t<n/2$ has at least $n-t$ temporal hops. Indeed the two closures differ only when the word crosses the selected cut an odd number of times, so its lifted time displacement is $t+dn$ for an odd winding $d$. This argument bounds the **operator norm** of each whole compressed difference by $2q^{j+1}$ at $j\ge n-t$, using the contraction before summing; below this length every compressed word is identical in the two closures. Their off-diagonal inverse difference has norm at most $2q^{n-t}/m$. Each individual closure's block has norm at most $q^t/m$. The original local charges and clover rows are common to the two seams, and the spatial norm product of the averaged source and summed sink is bounded. Apply these inequalities together with (2), multiply each normalized fixed-link contraction by its own vacuum Pfaffian, and integrate over the same gauge measure. With the common unmarked $Z_{\rm A}$ as denominator the difference between the antiperiodic and periodic marked integrals costs at most

$$
 C_m\left[q^{n-t}+\big(e^{12N^3q^n/(1-q)}-1\big)q^t\right].           \tag{4}
$$

For a centered difference apply (4) at each neighbor. Uniform spatial averaging uses point-source translation invariance in both closures. The signed integral with the periodic spin closure inserts $(-1)^F$ in the long arc, where $F$ denotes canonical fermion number modulo two. Hence half of this difference bounds the entire signed contribution from *odd* parity on that arc. The even-plus-odd and even-minus-odd traces use identical marked kernels. This applies to all six original rows, including the mixed electric rows, without a bound on the operator norm of the unbounded electric generator.

On the cubic torus at $t=N/3$, let $P_{\rm even},\widehat\delta_{\rm even}$ be the original raw products after retaining the even incoming eigenstates on the longer arc in **each** independent history. Keep the actual thermal vacuum $Z_N=Z_{\rm A}$. The individual raw row errors divided by $Z_N$ are $O_m(q^{2N/3})$ and the original and retained vacuum-normalized rows are $O_m(q^{N/3})$. Using the physical two-spin floor $\lambda=\min_\sigma\lambda_{\min}G_\sigma(N/3)=\exp[-MN/3+o(N)]$ from the [actual frequency theorem](positive_endpoint_frequency.md),

$$
 \limsup_{N\to\infty}\frac1N\log
 \frac{|P-P_{\rm even}|+|\widehat\delta-\widehat\delta_{\rm even}|}{(Z_N\lambda)^2}\le -M/3 .
$$

The retained short arc carries odd states because both clover–gluino insertions are odd. The comparison concerns the integrated signed contributions; the independent-history determinant still needs the ordering of the electric and magnetic spin responses. [Exact remaining sign test](../physical_period/positive_mass_spin_order.md)

[block]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_spatial_polar_endpoint.md
[seam]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/spin_seams_and_thermal_parity.md
[odd]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/thermal_parity_low_energy.md
[pure]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/pure_su2_pressure_ratio.md
[local]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/signed_spatial_curvature_law.md
[pressure]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/physical_pfaffian_mass_pressure.md
[entropy]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_entropy_curvature_moments.md

## Direct fine-link expansion with a bound on backward hops and spatial singular modes

The spatial-block expansion gives another reduction on the original gauge ensemble. For each neighboring time $u=t,t-1,t+1$ at $t=N/3$, pick integers $J,H\ge0$ with $u+2J<N-u$. Keep only temporal hopping orders $j\le u+2J$. Every contributing word then has winding zero relative to the direct arc and exactly $(j-u)/2$ hops in the reverse time direction. The discarded resolvent has norm at most $q^{u+2J+1}/m$ between the two sheets, by convergence of the **whole** series at each order.

To restrict the spatial blocks in these words, fix $\delta>0$ and on a single time slice write $K_m=V_s|K_m|$ for its unitary polar decomposition. Its singular values are at least $1+m$. Mark each singular value above $1+m+\delta$ with an independent occurrence of the common counting variable $z$, keeping the corresponding operator order. More explicitly, if $P_>$ is the spectral projector of $|K_m|$ on that interval, replace $K_m^{-1}$ by

$$
 X(z)=[I-P_>+zP_>]\,|K_m|^{-1} V_s^*,\qquad
 R=\frac{1+m+\delta}{1+m},\qquad \sup_{|z|=R}\|X(z)\|\le q .
$$

Use the direct sum of these matrices over all time slices. The thermal shift $U_t$ has norm one. Thus $(X(z)U_t)^j X(z)$ is an operator polynomial, and its coefficient of $z^h$ has norm at most $q^{j+1}R^{-h}$ by the circle integral. The [exact six-slice charged Wilson replay](check_temporal_windings.py) checks the first nonzero closed and open seam differences, every spatial high/low sum through degree six, and both original resolvents. This coefficient contains the ordered sum over all ways to have exactly $h$ high spatial singular factors, including the first and last inverses. In particular, there is no binomial loss. At $z=1$ sum only $h\le H$. Starting at $j=u$, the overall norm error from the two truncations obeys

$$
 \frac{q^u}{m}\left[q^{2J+1}+\frac{R^{-H-1}}{1-R^{-1}}\right].                             \tag{5}
$$

Contract all actual clovers and spin indices before averaging with the intact positive endpoint vacuum. Its source/sink norm product is uniformly bounded, and each exact row is $O_m(q^u)$. For $J/N\to\eta\in(0,1/6)$, $H/N\to\zeta>0$ and fixed $\delta>0$, telescoping the two independent signed products gives relative upper log rate at most $-\min(2M\eta,\zeta\log R)$ at speed $N$, in the same original units $(Z_N\lambda)^2$. Taking $\eta,\zeta,\delta\downarrow0$ by diagonal stages allows all three to vanish while the relative errors decay faster than $N^{-p}$ for every fixed $p$. For instance at stage $k>6$ use $J=H=\lfloor N/k\rfloor$ and $\delta=1/k$; for that fixed stage the rate is strictly negative. Choose increasing thresholds beyond which its relative error is below $N^{-k}$. This gives a common prescription for all six rows and the two products, without a quantitative growth rate for $k$.

On the low right singular space every spatial block satisfies

$$
 \|(K_m-(1+m)I)v\|^2
 \le [(1+m+\delta)^2-(1+m)^2]\,\|v\|^2 .
$$

Indeed expand the square and use $\operatorname{Re}K_m\ge(1+m)I$. Every retained ordered term has $o(N)$ reverse time hops and $o(N)$ spatial factors outside this near-scalar range. The estimates are for the summed coefficients, with the full compact vacuum. Particular high or reverse hops can still occur at either clover. A relative bound on those marked-end corrections or an independent electric/magnetic ordering would be required to give the signed numerator its upper-endpoint orientation.
