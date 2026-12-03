# Both signs after averaging all Ward source times

Wilson–Majorana B08.3.3, [Issue 107](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107), input `58ec55d6`. The November [massive-QCD absolute insertion bound](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Reservoir/Norm.lean#L17-L21) and [chiral marked reading](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77) motivate retaining the original insertion and vacuum. Let $M_+,M_-$ integrate the positive and negative parts of the real undivided kernel $F=uP+v\widehat\delta$ of the [original two independent histories](absolute_ward_contrast_pressure.md), with $u^2+v^2=1$. Use the spatially averaged source and the spatially summed sink, and average all temporal origins independently in the two histories **before taking either sign part**. Use the three sink lags $t-1,t,t+1$, $N=3t$, $V=N^4$, bare mass $|m|\le 1/2592$ and stiffness $s=4\log N$ or $2\log N$.

## Full temporal average

A fundamental center mask attaches a sign to each link. Its plaquette signs multiply the four-leaf clovers term by term and preserve every adjoint Wilson–Majorana cofactor. For $N\ge39$ the least possible maximal number of reversed plaquettes among mask laws which multiply **every source–sink leaf pair in mean by a common strictly negative number** is
$$
 Q_*=2\lfloor 3V/4\rfloor+2.
$$
A law supported at exactly $Q_*$ attains common multiplier $-a$, where $a=2Q_*/(3V)-1$. Put $R=e^{2sQ_*}/a$. Then
$$
 \min(M_+,M_-)\ \ge\ \frac{M_++M_-}{1+(R+R^{-1})/2}.                       \tag{1}
$$
In particular for all sufficiently large admitted periods both signs carry strictly positive weight for every mass and every unit contrast. Uniformly on the cap, for a constant $C$,
$$
 -3sV-9V\log s-CV \ \le\ \log M_\pm(s)\ \le\ -9V\log s+CV.              \tag{2}
$$
These bounds leave the sign of the integrated numerator $M_+-M_-$ at $(u,v)=(1,0)$ open.

**Necessity.** Write $Q$ for the number of reversed plaquettes. It is even since each link belongs to six plaquettes. In each of the six orientations, pair each plaquette with its translate by $t$ in time. A negative pair character occurs at a disagreement of the two signs. Each reversed plaquette belongs to just two of these directed pairs. If the common mean is $-a<0$, then $3V(1+a)\le2\mathbb E Q$. This forces the stated even lower bound. On each three-cycle of the shift by $t$ there are at most two disagreements, giving $a\le1/3$.

**Construction.** Put $w=\lfloor N/4\rfloor+1$ and $L=3N^3$. On a spatial slice let the sign of a link in direction $i=1,2,3$ based at $x$, with $0\le x_i<N$, be
$$
 (-1)^{\displaystyle\sum_{\substack{j<i\\\text{spatial axes}}}x_j+
        {\bf1}_{N\ {\rm odd},\, x_i=N-1}
        \displaystyle\sum_{\substack{j>i\\\text{spatial axes}}}x_j}.
$$
For $i<j$, the parity increment in direction $i$ of the direction-$j$ exponent is one except on its odd wrap. The direction-$j$ increment of the direction-$i$ exponent supplies the missing one there except when $x_j$ also wraps. Thus all spatial plaquettes are negative on an even torus. On an odd torus the only positive $ij$ plaquettes have $x_i=x_j=N-1$. The spatial negative count is $H=L-3N{\bf1}_{N\ {\rm odd}}$. Multiplying a whole parallel family at fixed $x_i$ by one sign leaves every curl unchanged. Choose these $3N$ family signs successively to minimize the modulus of the current sum of signed links. Each new addend has absolute value at most $N^2$, so the final sum has absolute value at most $N^2$.

Use this balanced spatial field on time layer 1, its negative on layer 2, and continue alternating through layer $w$. All other links are positive. The magnetic count is $B_0=wH$. Each of the $w-1$ interior time steps reverses all $L$ electric plaquettes. At the two ends the electric counts sum to $L$ for even $w$ and differ from $L$ by at most $N^2$ for odd $w$, by the balancing just proved. Hence the electric count $E_0$ satisfies $|E_0-wL|\le N^2$. For $D=B_0+E_0-Q_*$,
$$
 3N^3/2-3N^2\le D\le 6N^3+N^2,\qquad |E_0-B_0|\le2N^2.
$$
The first lower bound uses $w-N/4\ge1/4$ and $Q_*\le3V/2+2$. Write the even $D=6j+10l$ with $l\in\{0,1,2\}$, choosing $10l$ to match $D$ modulo six. Then $j$ is a nonnegative integer.

Away from the seams and layer ends all six plaquettes incident to a link are negative. Flip $l$ disjoint pairs of parallel temporal links at time 2, with the two bases in a pair adjacent in spatial direction 1. Each pair removes ten electric flips because its two stars share exactly one face. For the remaining $j$ single flips take times $4,\ldots,w-1$ and spatial coordinates $2,\ldots,N-3$, with even sum of the four coordinates. Distinct links of the same direction at these sites have disjoint plaquette stars. There are at least $\lfloor(w-4)(N-4)^3/2\rfloor> D/6$ sites for $N\ge39$, since $w\ge10$ and $3(N-4)^3>2N^3$. Their stars avoid the paired flips. If all singles are temporal, the final counts in magnetic, electric order are $(B_0,E_0-6j-10l)$. If all are spatial in direction 1, they are $(B_0-4j,E_0-2j-10l)$. Both totals equal $Q_*$. Also
$$
 B_0-Q_*/2\ge D/2-N^2>0,\qquad
 B_0-4j-Q_*/2\le-D/6+N^2+40/3<0 .
$$
Mix the two masks to obtain expected magnetic and electric counts $Q_*/2$ each. Average spatial permutations and all spacetime translations. Every plaquette then flips with probability $Q_*/(6V)$. In each translated mask all flipped plaquettes have base times within a band of diameter $w<t-2$. The two leaves of a marked pair have base times differing by $t-2$ through $t+2$ modulo $N$, so they cannot both flip. Their mean product is $1-4Q_*/(6V)=-a$. This holds before the origin sums, including the antiperiodic spin seam. The [direct recount](check_full_time_ward_center_signs.py) constructs both masks and checks every four-dimensional plaquette at $N=39,42,45,48,51,54$.

**Integration and sharpness of the action bound.** With one history fixed, averaging masks in the other changes $F$ to $-aF$. Haar invariance and the Wilson action change of at most $2Q_*$ give either sign mass at most $R$ times the opposite mass. The signed integral over the first history still has the same eigenvalue under masks on the second history. Applying the one-history bias bound twice gives $|M_+-M_-|\le[(R-1)/(R+1)]^2(M_++M_-)$ and (1), also with the two row assignments symmetrized. Apply the [cap-uniform absolute pressure theorem](absolute_ward_contrast_pressure.md#the-full-bare-mass-cap) to the identical fully averaged kernel. Since $1\le 2Q_*-3V\le4$, $\log R\le3sV+4s+\log(3V)$, proving (2).

More generally a random mask gives the action factor $\mathbb E[e^{2sQ}]/a$. Put $d(q)=2q/(3V)-1$. Necessity gave $a\le\mathbb E d(Q)$. For even $q$ with $d(q)>0$ the ratio $e^{2sq}/d(q)$ increases with $q$ at both stiffnesses, since its consecutive ratio is at least $e^{4s}/5>1$. For $d(q)\le0$ one has $e^{2sq}\ge R d(q)$ as well. Averaging proves $\mathbb E[e^{2sQ}]/a\ge R$. The sharpness concerns common reversal of all leaf characters with the universal Wilson action cost $2Q$.

## Period 36

At the first admitted period the following six temporal profiles give (1) with $R=(99/4)e^{38sL}$. On the first $l$ slices use spatial links $(-1)^{x_1+\cdots+x_i}$ in direction $i$, and use positive spatial links on the remaining slices. The magnetic sign $b_h$ at base time $h$ is $-1$ on those $l$ slices and $+1$ elsewhere. At each of the transition times $l-1,35$ choose the temporal links independently between the identity and $(-1)^{x_1+x_2+x_3}$ with probability one half. Every temporal face there has mean sign $e_h=0$, and exactly half flip per spatial orientation on every realization. At the other times use the temporal checkerboard on the listed set and the identity elsewhere, giving $e_h=-1$ on that set and $+1$ elsewhere.

| Weight in units of $1/22$ | $l$ | Negative electric layers away from the transitions |
|---:|---:|---|
| 5 | 10 | $1,\ldots,8$ |
| 3 | 9 | $0,\ldots,7,24$ |
| 5 | 9 | $0,\ldots,7,34$ |
| 3 | 9 | $0,\ldots,7,19$ |
| 3 | 10 | $2,\ldots,8,10$ |
| 3 | 9 | $0,\ldots,6,33,34$ |

Each mask flips $19L=2659392$ faces. Uniform time translation turns each pair multiplier into its cyclic correlation. In source–sink order the base-time differences are $11,12,13$ for magnetic–magnetic, $10,\ldots,13$ for magnetic–electric, $11,\ldots,14$ for electric–magnetic and $10,\ldots,14$ for electric–electric. At distinct transition times the choices above are independent. The [exact replay](check_full_time_ward_center_signs.py) sums the cyclic products of $b_h,e_h$ with the six weights and gives $-4/99$ for every one of these sixteen entries. The resulting bound uses the original full-time kernel at this period. Optimality at $N=36$ is open.

## Separated source times

For a normalized set of $k$ source-time weights, suppose distinct selected sheets are nonadjacent and no ordered pair of selected times differs by $t-2$ through $t+2$ modulo $N$. Use the same support for both histories with independently averaged origins. Every source leaf sees exactly its own [spatial sheet mask](spatial_probe_ward_center_signs.md), and every sink is untouched. Uniformly translating the complete support independently in each history gives the full temporal average. Convexity of absolute value and translation invariance of the original measure therefore bound the absolute integral for this sparse support below by the full one. Translating the antiperiodic cut is a fermion change of variables; the source and sink transform with the propagator. The cofactor bound of the same pressure theorem gives the upper bound for each support.

In this sheet class the exact cost is $Q_k=2\lfloor3kL/4\rfloor+2$. In fact, if the common source-leaf mean is $-a_k<0$, the expected total number of changed faces is $3kL(1+a_k)/2$ and is supported on even integers. To attain $Q_k$, assign either $q=2\lfloor3L/4\rfloor$ or $q+2$ flips to each sheet, using $(Q_k-kq)/2$ high sheets. This integer lies between 1 and $k$. On an assigned sheet of cost $b$, the [fixed-count construction](spatial_probe_ward_center_signs.md#least-possible-maximal-number-of-flipped-faces) works at both costs. The candidate negative-link counts $\lfloor b/3\rfloor,\lceil b/3\rceil$ are within two of $L/2$ and the desired even magnetic count is within four of $L/2$, the bounds used in that construction. Mix to give mean negative-link and magnetic counts $b/3$ each. Permute sheet assignments and average the spatial symmetries, obtaining $a_k=2Q_k/(3kL)-1$. Disjoint sheets give total cost exactly $Q_k$.

Formula (1) holds with $R=e^{2sQ_k}/a_k$. For every fixed $C_0>0$, $k\le C_0N/\log N$ gives $2sQ_k+\log(1/a_k)\le CV$ at both stiffnesses. Consequently
$$
 -9V\log s-CV\le\log M_\pm(s)\le-9V\log s+CV
$$
for each sign, uniformly in the mass cap, the contrast and these separated supports. A growing example has times $0,2,\ldots,2(k-1)$ with $k=\max(1,\lfloor N/(8\log N)\rfloor)$. The full-time bound (2) has the larger loss $3sV$.

Li Botao, human operator. OpenAI Codex calculation and independent internal OpenAI Codex mathematical review by transfer_review.
