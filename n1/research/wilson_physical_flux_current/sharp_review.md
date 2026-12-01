# Sharp leading kinetic costs from the Gauss constraints

**Independent review by OpenAI Codex.** Use the signed-mass physical Wilson transfer $T$ on a spatial $N^3$ torus, $N\ge8$, $\beta\ge4$, $|m|\le1/2592$. The Schatten order $M\ge3$ is an integer temporal period, and $M=\infty$ denotes operator norm. For $P_l$ the projection onto doubled spin $l$ on a specified bond, and $Z_{d/2}$ the partition with static spin $d/2$ at both ends, the leading costs are
$$
 \lim_{l/\beta\to\infty}
 \frac{-\log(\|P_lTP_l\|_M/\|T\|_M)}{l\log(l/\beta)}=4,\qquad
 \lim_{d/\beta\to\infty}
 \frac{-M^{-1}\log(Z_{d/2}/Z)}{d\log(d/\beta)}=1 .
$$
Both limits are uniform in the displayed parameters. At $M=\infty$ the partition-root ratio means the ratio of physical transfer norms in the two sectors.

## Sharp coefficient in the screening estimate

For a specified internal assignment the proof of [screening (26) and (29)](screening.md) before absorbing constants gives the exponent
$$
 -E_r+C E_{\partial,r}+C\beta |I_r|
       +\frac{2}{M}\sum_{e\in I_r}\log(l_e+1).
$$
The coefficient one comes from the exact product of internal kinetic eigenvalues. For fixed $0<\delta<1$ spend at most $\delta E_r/8+C_\delta\beta |I_r|$ on the multiplicities. Choose the first shell with $C E_{\partial,r}\le\delta E_r/8$, giving the same geometric growth with a positive rate depending on $\delta$. Spend another $\delta E_r/8$ on summing assignments, at cost $[C_\delta\beta]^{|I_r|}$. With $|I_r|\le C|S|(1+r)^3$ and $E_r\ge h\alpha_\delta^{\max(0,r-1)}$, $h\ge A_\delta\beta|S|$ absorbs all volume costs and the summation over radii using the remaining fractions of $\delta E_r$. Consequently, for the high seed-energy projector $R_h$,
$$
 \|T^{1/2}R_hT^{1/2}\|_M/\|T\|_M\le e^{-(1-\delta)h}
 \qquad(h\ge A_\delta\beta |S|).
$$
One may first leave a constant prefactor and exponent $1-\delta/2$, then absorb it by increasing $A_\delta$. Letting the integer $M$ increase gives the claim also for $M=\infty$. The same calculation compares the high-seed *charged* mark norm to the uncharged transfer norm when removing the two adjacent static factors; the charged vertex multiplicity costs at most $5$ per site and changing parity along the joining bond preserves the required target parity. All constants are independent of the doubled static spin $d$. This comparison uses the common exterior representation without static factors.

## The marked bond

Let $e$ carry doubled spin $l$. At each endpoint the Fock representation has doubled spin at most four, so the sum of its five other edge labels is at least $l-4$. These ten bonds have ten distinct far endpoints on the cubic lattice with $N\ge8$. Their total label sum is at least $2l-8$. If the first-layer label at such a far endpoint is $b$, the sum of its five other labels is at least $b-4$. The resulting new bonds are all outside the previous eleven bonds, and each can occur at most twice. Their distinct label sum is at least $(2l-8-40)/2=l-24$. Including the center and both layers gives a fixed seed of at most $61$ bonds with total doubled label at least $4l-32$.

For $u_j=\log(\lambda_0/\lambda_j)$ the Bessel recurrence gives
$$
 u_j\ge \log((j+1)!)+j\log(2/\beta)
 \ge j\log[2j/(e\beta)] .
$$
Set the right side equal to zero at $j=0$. By convexity and monotonicity of the resulting sum bound at total label $4l-32$ when $l/\beta$ is large, the seed energy is at least $(4l-32)\log[2(4l-32)/(61 e\beta)]$. The marked physical projection is dominated by the corresponding energy event. The sharpened estimate and then $\delta\downarrow0$ give the lower limit four for the normalized negative logarithm.

For the opposite direction select any elementary square containing $e$. The previously proved volume-uniform second moment implies that all four doubled labels are at most $L_0=\lceil C\sqrt\beta\rceil$ with probability at least $1/2$ for a sufficiently large numerical $C$; use Markov's inequality and sum four failure probabilities. Let $P_{\rm low}$ denote this event. Replicating it in time gives $\|P_{\rm low} T P_{\rm low}\|_M\ge\|T\|_M/2$. Detach those four spatial bonds only in the two compressions, costing $e^{C'\beta}$ after taking the time root. For each low assignment, let $j_e$ be its original doubled central label. Add the nonnegative integer $k=l-j_e$ to each of the four doubled labels. For each vertex the two internal legs with labels $i,j$ allow resultant labels
$$
 |i-j|,\ |i-j|+2,\ldots,i+j.
$$
After adding $k$ to both, this interval keeps its lower end and increases its upper end by $2k$, with every old irrep still of multiplicity one. Each old exterior multiplicity-space trace therefore occurs with at least its old multiplicity at the new assignment. The kinetic cost difference is at most $4u_{l+L_0}$. A specified new assignment arises at most $L_0+1$ times because $j_e$ determines $k$ and then the entire original assignment. Thus for $l\ge L_0$,
$$
 \frac{\|P_lTP_l\|_M}{\|T\|_M}
 \ge\frac{e^{-C'\beta-4u_{l+L_0}}}{2(L_0+1)^{1/M}}.
$$
The Bessel upper bound $u_n\le n\log(1+2(n+1)/\beta)$ and $L_0/l\le C/(l/\beta)$ make the upper limit of the normalized negative log at most four. The terms $C'\beta$ and $\log(L_0+1)$ divided by $l\log(l/\beta)$ tend uniformly to zero. The finite-period bounds pass directly to the operator norm.

## The static pair

At one of its charged endpoints the six labels have sum at least $d-4$ on the physical charged sector. The seed includes all six bonds and their endpoint tiles, and can be enlarged by a fixed number of tiles so both static vertices are interior. By the same convexity argument the seed energy is at least $(d-4)\log[2(d-4)/(6e\beta)]$ when $d/\beta$ is large. Apply the charge-removal comparison above to the entire charged identity. This gives lower logarithmic limit one, uniformly in $M$.

Conversely restrict the uncharged central link to its label $j\le L_0$, with probability at least $1/2$, and detach just that bond in the charged and uncharged transfers. For each such $j$ assign doubled label $j+d$ to this bond in the charged sector. At both ends
$$
 V_{j/2}\ \subset\ V_{(j+d)/2}\otimes V_{d/2}
$$
with multiplicity one. Every old external sector remains available, the assignment is injective, and the increase of kinetic cost is at most $u_{d+L_0}$. Therefore $(Z_{d/2}/Z)^{1/M}\ge e^{-C\beta-u_{d+L_0}}/2$. The same upper Bessel estimate gives upper logarithmic limit one, also for the transfer norm ratio.

## Single-time and cavity consequences

The physical *single-time* probability $Q(l)$ admits $Q(l)\le \|P_lTP_l\|_M/\|T\|_M$ by Hölder. Hence for each $0<\epsilon<1$ and $l\ge A_\epsilon\beta$,
$$
 Q(l)\le e^{-(4-\epsilon)l\log(l/\beta)} .
$$
The upper and lower Bessel bounds give $u_l/[l\log(l/\beta)]\to1$ uniformly on the same scale. Spending a further arbitrarily small fixed fraction of the exponent to sum the tail yields $\mathbb E_Q e^{(4-\epsilon)u_l}\le e^{C_\epsilon\beta}$. For the normalized temporal plaquette cavity coefficient $a_l=Q(l)/[(l+1)\lambda_l]$, this also gives
$$
 (l+1)a_l\le \lambda_0^{-1} e^{-(3-\epsilon)l\log(l/\beta)}
 \qquad(l\ge A'_\epsilon\beta).
$$
The coefficient's absolute value satisfies the corresponding upper bound for separated bounded probe insertions, multiplied by their norm factors, using the repeated marked Schatten estimate before thermal Hölder. The lower proof compares repeated compressions. It does not establish the same lower estimate for an individual single-time $Q(l)$ or its cavity coefficient.
