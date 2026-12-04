# A center average for full Ward currents at their physical clocks

Li Botao (human operator), OpenAI Codex. Wilson–Majorana B08-wilson, [Issue 15][issue], input [4f123d90][input]. The [archived energy test](ward_recorded_energy_response.md) needs the local leaf rows to cancel the Haar residual on each input. At even periods a single center flip below reverses the **entire spatially summed clover**, simultaneously for both spin traces. It keeps the adjoint Majorana matrix identical. The construction also gives a bound on the contribution of the excluded fields for the physical signed numerator on the entire required family.

Use the original Wilson stiffness $\beta=4\log N$, $3\mid N$, $N\ge36$, physical separation $t=N/3$, $V=N^4$ and cap $|m|\le d=1/2592$. Denote by $P$ the signed Ward numerator in units of the original thermal partition squared, and by $P_{\rm keep}$ the numerator with the restrictions below made independently in each row integral, in the same units. Then
$$
 |P-P_{\rm keep}| < 2^{-V/5},\qquad
 |P-P_{\rm keep}|_{N=36}<2^{-500000}.                              \tag{1}
$$
The retained determinant uses the physical signed rows throughout. The same bound applies if the restriction is made after the orbit sum in equation (2), whose two factors lie in $[0,1]$ on its positive representatives. Its sign is undetermined. A strictly negative retained value below minus the corresponding bound would transfer to the original reading.

## The two independent center flips

Use source time zero, translating everything together for another origin. Write $k=\max(1,\lfloor N/24\rfloor)$. The two lists of extra clocks are $4+2j$ and $t+5+2j$, respectively, $0\le j<k$. At an extra clock negate all outgoing spatial links. This leaves its spatial plaquettes invariant and reverses all three temporal plaquette orientations at both adjoining time intervals. The lists are separated from the two clovers and from each other, including the periodic wrap. Indeed $2k+2<t-3$ and $t+2k+3<N-2$. Neighboring extra clocks in a list have disjoint affected faces. Extra temporal faces belong to the physical transfer direction.

For even $N$, use, in addition, three successive spatial-link time layers starting at $-1$ for the source, or five starting at $t-2$ for the sink. At layer offset $b=0,\ldots,\ell-1$ of such a slab, multiply the spatial link in direction $i=1,2,3$ at spatial coordinates $x$ by
$$
 (-1)^{b+\sum_{\substack{1\le j<i\\{\rm spatial\ axes}}} x_j}.
$$
Leave the temporal links fixed. The parity is periodic in space. Every spatial plaquette of the slab and every temporal plaquette between two of its layers reverses. Thus all source leaves reverse at time zero; the other slab reverses every sink leaf at all three clocks $t-1,t,t+1$. This applies to the full spatial wall used in the thermal records. For odd length $\ell$, both external layer offsets are even. On each external boundary the first spatial direction contributes zero changed temporal faces, the other two each contribute half of their $N^3$ faces. In total the changed spatial and temporal face counts for either flip are
$$
 3\ell N^3,\qquad (3\ell-1+6k)N^3, \qquad \ell=3,5 .
$$
The two sets of changed faces are disjoint. Let $H_1,H_2$ be the sums of the original fundamental half-traces on the respective sets. Keep $H_1,H_2>kN^3$ at each origin. The event is common to both spin projections, all spatial positions and the three sink clocks.

For one original undivided row $R$ at this origin, with total action deficit $E$ and Haar variables $U$, the exact uncut identity is
$$
 \int R e^{-\beta E}\,dU
 =\int_{H_1>0,\,H_2>0}
   R e^{-\beta E}(1-e^{-2\beta H_1})(1-e^{-2\beta H_2})\,dU .       \tag{2}
$$
Indeed flipping either set reverses the entire row and its own $H_i$, fixes the other $H_i$, and adds $2H_i$ to $E$. Summing an orbit starting from its positive representative gives (2). Orbits with a zero $H_i$ cancel. The corresponding conditional average at test stiffness $\lambda$ uses the unchanged row times $\tanh(\lambda H_1)\tanh(\lambda H_2)$ when conditioning in the Wilson weight at that same stiffness. Thus the unnormalized orbit sum has a double zero at Haar stiffness before averaging any fields. Only the two face sums and the original row are needed per time origin. The original signed Pfaffian and all saturation sectors have been retained.

At odd $N$ a spatial binary link flip cannot reverse every square in a coordinate plane: the product of all face signs there is $+1$, whereas $N^2$ is odd. Instead expand each original row in its separated leaf pairs. Add to each of the two distant lists of extra clocks a flip of one edge of the corresponding marked leaf. This changes at most six further faces, disjoint from all extra faces and from the other flip, and gives (2) for that term. For the **common** restriction used in (1) require that each extra-clock half-trace sum alone exceed $kN^3+6$. This event is independent of the chosen edges, leaf terms, spatial positions and spin projections. It puts every term's $H_1,H_2$ above $kN^3$. Restore the finite sums with their original coefficients.

## Absolute error in the original signed-vacuum units

If an even-period flip violates the restriction, its temporal faces have total deficit at least $(5k-1)N^3\ge4kN^3$. Indeed their excess in number over the spatial faces is $(6k-1)N^3$. Bound the sum of spatial half-traces below by minus the number of spatial faces. At odd period the bad extra-clock set has $6kN^3$ temporal faces and deficit at least $5kN^3-6\ge4kN^3$. Either tested temporal set has at most $20kN^3$ members.

In the positive mass $+d$ gauge probability, decrease the stiffness on just this specified temporal set by half. The original [temporal transfer bound, eq. (4)][transfer] bounds the expectation of the exponential of half the stiffness times the selected deficit by $2^{3/2}$ per selected face. The positive law then gives bad-set probability at most
$$
 2^{30kN^3}e^{-2\beta kN^3}=(2^{30}/N^8)^{kN^3}.
$$
There are two sets per history. For the original Wilson matrix $D_m$, let $W$ be the positive Hermitian part of its massless matrix. Then
$$
 D_d^\dagger D_d-D_m^\dagger D_m=(d-m)(2W+d+m)\ge0 .
$$
The positive mass matrix has smallest singular value at least $d$. It follows by singular-value comparison that every single-pair undivided cofactor on unit rows is bounded by $d^{-1}p_d$, with $p_d$ the original positive-mass Pfaffian. In the [thermal Fock mass comparison][mass], all factors $b_i+m$ for unoccupied modes increase with $m$, and $b_i\ge1$. The same positive transfer comparison gives $Z_d/Z_m\le[(1+d)/(1-d)]^{6V}$ on the whole cap, where $Z_m$ is the true signed vacuum. The original spin, clover and spatial sums cost at most $L=2304N^3$ per reading, also if the four clover leaves are expanded with their $1/4$ weights. [Full-row bound][bulk]

Each dropped row therefore costs at most twice the displayed probability bound times $L d^{-1} Z_d/Z_m$. Each unrestricted or retained absolute row costs at most $L d^{-1} Z_d/Z_m$. Expanding the differences in the two independent products of the numerator gives
$$
 |P-P_{\rm keep}|\le
 8L^2d^{-2}(2593/2591)^{12V}(2^{30}/N^8)^{kN^3}.                  \tag{3}
$$
Use $k\ge N/48$, $2^{30}/N^8<2^{-11}$ and $(2593/2591)^{768}<2$. Also $8L^2d^{-2}<2^{51+6N}<2^{V/512}$ for $N\ge36$. Since $11/48-1/64-1/512>1/5$, (3) implies (1). At $36$, $(2^{30}/36^8)^3<2^{-34}$ and $8L^2d^{-2}<2^{80}$. The exponent $34\cdot36^3/3-36^4/64-80$ exceeds $500000$. These are absolute errors in the original units. They do not give a lower bound on the magnitude of the retained numerator.

[Exact integer and periodic geometry checks](verify_ward_center_slabs.py) · [Independent internal review](ward_center_slabs_review.md)

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/15
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/4f123d904d576ff139cd6736fbe04a2f87e230f5
[transfer]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/temporal_plaquette_transfer.md#L31-L56
[mass]: clover_trace_floor.md
[bulk]: negative_mass_bulk.md
