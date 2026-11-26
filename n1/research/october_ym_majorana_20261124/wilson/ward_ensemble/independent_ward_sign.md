# Independent sampling bounds for the signed physical Ward integrals

Let $\mu$ be the original pure Wilson probability, $N$ the finest side, $V=N^4$ its volume and $\beta$ its stiffness at a fixed October period. For the undivided Ward insertion $Y$ on $k=1$ or $k=2$ independent thermal fields, take at most $\beta^q$ predetermined interior times, fixed $q\ge0$, and $m=-b_N/\beta+x/\beta^p$ with bounded $b_N$, fixed $p\ge1$ and these choices independent of $x$. For almost every fixed displacement $x$ and all sufficiently large cutoffs,
$$
 1\le\frac{(\mathbb E_{\mu^{\otimes k}}Y^2)^{1/2}}{|\mathbb E_{\mu^{\otimes k}}Y|}
 \le \exp[CV\beta^{-2/3}(1+\log\beta)^6].                                 \tag{1}
$$
The same three observables and real signed normalizations as in the [rooted Ward estimate](../averaged_gap/funded_ward_rooted_pressure.md) are used.

**Positive reference.** At $v=1/\beta$, $P_v$ denotes the positive thermal Pfaffian and $Q_N(v)$ its value at the identity field. Put $h=(1+\log\beta)^2$ and write $E$ for the total plaquette price. The [pointwise Pfaffian comparison](../averaged_gap/funded_wilson_pfaffian_sandwich.md) gives $P_v/Q_N(v)\le e^{Ch(E+N^2)}$. Squaring and integrating,
$$
 \frac{\mathbb E_\mu P_v^2}{Q_N(v)^2}\le e^{2ChN^2}
 \frac{Z_{\rm g}(\beta-2Ch)}{Z_{\rm g}(\beta)}.
$$
Throughout this stiffness interval the pure mean price is at most $C V/\beta$ for large $N$. Integrate the logarithmic derivative of $Z_{\rm g}$ and use the same comparison's lower bound on $\mathbb E_\mu P_v$. This yields
$$
 1\le \frac{(\mathbb E_\mu P_v^2)^{1/2}}{\mathbb E_\mu P_v}
 \le e^{Ch(N^2+V/\beta)} .
$$
The original clover cofactor bound on each field gives
$|Y|\le e^{C_M V/\beta}\prod_{i=1}^k P_v(U_i)$ after absorbing spatial sums and powers of $\beta$ for $|m|\le M/\beta$. The rooted polynomial lower bound gives
$|\mathbb E Y|\ge(\mathbb E_\mu P_v)^k\exp[-C V\beta^{-2/3}(1+\log\beta)^6]$ at all the selected times and masses. Combining these two bounds with independence proves (1).

**An exact sampler for the pure input.** Store the four independent Haar link variables at their positive basepoint. For any box, include its plaquettes whose four link basepoints all belong to the box. Recursively bisect every side of length greater than one into two near-equal parts. For each parent, sample all children independently from their own included Wilson weights. Pay each newly present plaquette by accepting the resulting tuple with probability $e^{-\beta E_{\rm new}}$, where $E_{\rm new}$ is the total price of just those plaquettes. On rejection redraw every child independently. Single-site boxes have just their four Haar links. At the root include the actual periodic gauge plaquettes. Induction and acceptance–rejection give the original pure Wilson law exactly at every box. Thermal spin seams enter $Y$ only. Independent calls give independent gauge fields.

If the parent's longest side has length $s$, a new plaquette crosses a partition plane in one of its two coordinate directions. For each normal coordinate there are at most two such planes, including the ambient periodic seam whenever that coordinate still has its full extent. At most $3s^3$ positive plaquettes per plane can cross, by the three choices of the other direction and the position of the basepoint. Each price is at most two. Thus acceptance is at least $e^{-48\beta s^3}$. At level $j$ the longest side is at most $\lceil N/2^j\rceil$ and there are at most 16 children per call. Summing the cubes of the side bounds down one branch costs at most $C N^3$. Consequently the expected number of arithmetic operations for one independent whole field is at most $N^C e^{C\beta N^3}$, including the products of child counts and the polynomial per-attempt evaluations. This is an operation count with exact Haar draws, arithmetic and accept/reject tests. The finite cluster chains use their recorded Metropolis transitions.

**Sign and work.** On each independent draw evaluate the original polynomial $Y$ using complementary Pfaffians, with two independent fields for a determinant. At any fixed mesh the number of arithmetic operations for the finitely many clover insertions and Pfaffians per observation is polynomial in $V$. For $s$ independent observations the sample mean has relative mean-square error at most $s^{-1}\mathbb E Y^2/|\mathbb E Y|^2$. For $s\ge 8\mathbb E Y^2/|\mathbb E Y|^2$, Chebyshev's inequality bounds the probability of a wrong sign by $1/8$. For the selected times the probability that any of the three signs fails is bounded by $3\beta^q$ times the per-observable bound. Taking medians of independent batches makes the last probability at most any fixed tolerance using $C(1+\log(2+\beta^q)+\log(1/\mathrm{tolerance}))$ batches. The resulting expected arithmetic work for fixed tolerance is at most
$$
 \exp[C V\beta^{-2/3}(1+\log\beta)^6+C\beta N^3+C\log V]=\exp[o(V)] .
$$
One predetermined batch size is $s=\lceil\exp[V\beta^{-2/3}(1+\log\beta)^7]\rceil$. For every covered $x$ it eventually exceeds the required second-moment ratio times eight. For an odd number $B$ of independent batches, the probability of at least $B/2$ wrong signs is at most $2^B(1/8)^{B/2}=2^{-B/2}$. Choose the least positive odd $B\ge 2\log_2[3\beta^q(1+\beta)^2]$. Then the failure probability for any selected sign is at most $(1+\beta)^{-2}$ at all sufficiently fine meshes. These probabilities are summable over the geometrically refining October depths. Thus for almost every simulation sequence all signs are correct from some depth onward, for each covered fixed displacement. This predetermined schedule also has expected work $\exp[o(V)]$. The cutoff after which (1) holds does not supply a practical job length at $N=6$. The subvolume exponent is for the stated number of preselected physical times. The calculation gives no sign in advance.

**Deterministic alternative.** For the [fine Haar moment criterion](fine_ward_cubature.md), positivity of $W_J\le W$ gives
$$
 \sqrt{Q(W_J)Q(Y^2W_J)}\le Z_{\rm g}^k(\mathbb E_{\mu^{\otimes k}}Y^2)^{1/2}.
$$
The polynomial approximation with $J=\lceil V\beta^{-3/2}\rceil$ has $\eta\le e^{-(3/4)J\log J}$. By (1) and $V\beta^{-2/3}(1+\log\beta)^6=o(J\log J)$, eventually $\eta\sqrt{Q(W_J)Q(Y^2W_J)}<|\int Y W\,dH|/2$. Inequality (2) of the cubature then forces the finite sign certificate to succeed for almost every fixed $x$ at the selected times. This result bounds the necessary degree per link. The numbers obtained by computing the full Haar moments, and the interacting mass at which the signed numerator changes sign, remain open.

[Independent review of the sign and sampling bounds](independent_ward_sign_review.md)
