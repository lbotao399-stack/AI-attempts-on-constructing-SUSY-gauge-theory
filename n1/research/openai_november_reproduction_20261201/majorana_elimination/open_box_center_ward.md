# Local adjoint clovers at the physical Ward time

Li Botao, human operator. OpenAI Codex, calculation for Wilson–Majorana B08.3.3, [Issue 107][issue]. Input [7edf8320][input]. The November QCD lemma `sheer` bounds the marked integral by the absolute density norm times the pointwise test bound. The chiral SU(5) lemma `paid` divides the marked integral by the partition of its transported density under its ferry and test-family hypotheses. We use the original signed Majorana partition in both comparisons below. [QCD][qcd] · [SU(5)][su5]

On the periodic gauge torus of side $N=3t$ put $\beta=4\log N$ and retain the antiperiodic gluino time seam. Around each original clover vertex take the open cubical complex of vertices at coordinate distance at most $r$ in each direction. Choose any lift of its adjoint links to fundamental links. Write $q_p$ and $w_p$ for the half-trace and based imaginary quaternion vector of an oriented leaf $p$. For signs $\epsilon$ on the box links let $z_p$ be their product around $p$. Replace the leaf vector by
$$
 w_p\,
 \frac{\sum_{\epsilon\;\mathrm{box\ link\ signs}}
             z_p\exp(\beta\sum_{f\;\mathrm{box\ plaquettes}}q_fz_f)}
      {\sum_{\epsilon\;\mathrm{box\ link\ signs}}
             \exp(\beta\sum_{f\;\mathrm{box\ plaquettes}}q_fz_f)}.       \tag{1}
$$
Every boundary link sign is summed. A change of lift relabels the signs in both sums and changes the reference vector by the same face sign as the numerator. A gauge change conjugates the resulting vector at the clover vertex. Formula (1) uses only the prescribed adjoint links. The common signed Wilson–Majorana law, both spin projections, the centered shifts at $t\pm1$, the spatial sums and the two independent histories in each determinant retain their original definitions.

Let $r\to\infty$ with $2r<t-1$ and fix $0<b<77/100$. Uniformly for $|m|\le1/2592$, $m\ge-b/\beta$, on replacing both clovers by (1), each of the six signed Ward readings divided by $Z_m$, and either determinant divided by $Z_m^2$, has error satisfying
$$
 \limsup_{N\to\infty}\frac{\log|\mathrm{error}|}{r\log N}
 \le -\frac{32}{3}.                                                    \tag{2}
$$
Here $Z_m$ is the original signed partition and $\log0=-\infty$. The prescription is local even on a sequence $r/N\to0$. In particular take $r=\lceil N/\beta\rceil$. The absolute upper exponential rate per $N$ is $-8/3$. In units of the least eigenvalue of the original current Wronskian the same upper rate holds on $-b/\beta\le m\le C_0/\beta$ for each fixed $C_0>0$. At $m=1/2592$ the relative upper rate per $N$ is $-8/3+2\log(1+1/2592)/3$. These are errors in a signed physical comparison at time $N/3$.

## Removing a center component on an open box

Take the first lift to be the actual field and the second to be sampled from the probability in (1) on this fixed adjoint box. Two disagreeing faces are adjacent when they belong to a common 3-cube. On every cube the product of the relative signs is one. Thus every connected component $D$ of the disagreement is a closed binary 2-cochain on the box, including components touching the boundary. The box is contractible, so $D$ is the face coboundary of link signs. Flipping that cochain **in the free copy alone** deletes $D$. For a specified entire component this is an injection into the free configurations without it, with constant weight ratio $\exp[-2\beta\sum_{f\in D}q_f]$ relative to the actual lift. Link representatives of each face assignment have the same multiplicity. Consequently the conditional probability of that component is at most the minimum of one and this ratio.

If $D$ misses every boundary face, its zero extension is closed on the full periodic lattice. All six coordinate 2-torus periods vanish by choosing transverse translates missing the box. It is therefore also exact on the torus. In the joined integral swap the two face assignments on the component containing the marked leaf, when that leaf disagrees and its component misses the boundary. This involution preserves both Wilson weights in product, the free-box denominator, the Haar measure and every adjoint entry of the oriented two-row cofactor. For example, choose a fixed link representative of each extended exact cochain, and multiply both copies by it on their respective domains. Their disagreement stays fixed. Only faces in $D$ flip. The two choices for the marked leaf are interchanged. The second clover lies in a disjoint box, where all face readings are preserved. Telescoping the two leaf replacements bounds their integrated error by twice the sum of the two cofactor-weighted boundary-reaching probabilities, times the bounded source coefficients. This argument also applies to zero modes, using undivided cofactor entries at a singular field.

## Cost of an entire component

Let $F_1$ be the product of Wilson singular pairs omitting the smallest pair, and $a=c_b/\beta$ the [clipping floor][clipped]. For any set $H$ of faces all containing one axis, for fixed $0<\lambda<1$, the [tilted clipped partition proof before equation (2)][tilt] gives, eventually and uniformly in $H$ and $m$ above,
$$
 Z_m^{-1}\int F_1e^{-\beta E}
  \exp[(1-\lambda)\beta\sum_{f\in H\;\mathrm{faces}}(1-q_f)]\,dU
 \le 8a^{-1}\lambda^{-3|H|/2}.                                       \tag{3}
$$
Here $E$ is the fundamental Wilson plaquette energy and $dU$ is product probability Haar. The estimate follows there from $F_1\le a^{-1}H_a$, the tilted positive clipped partition and the transfer bound at the rotated seam. Thus (3) controls the exponential tilt itself. In what follows Hölder is used on the positive unnormalized measure $F_1e^{-\beta E}dU/Z_m$.

Write $n=|D|$, $s=(1-\lambda)\beta$. Since $0<s<2\beta$, the conditional probability bound is at most $\exp[-s\sum_{f\in D}q_f/2]$. Each face belongs to two of the four axis families. Four-factor Hölder in (3) therefore bounds the integrated probability in the above units by $8a^{-1}\lambda^{-3n/4} e^{-sn/2}$.

Choose one axis and let $T$ count faces in $D$ transverse to it, with $L=n-T$ longitudinal faces. The same conditional probability bound is at most
$$
 \exp\!\left[-2sT/3+
  (s/3)\left(2\sum_{f\;\mathrm{transverse\ in}\ D}(1-q_f)
            +\sum_{f\;\mathrm{longitudinal\ in}\ D}(1-q_f)\right)\right].
$$
Indeed its exponent is $-2s\sum_{f\in D}q_f/3+s\sum_{f\;\mathrm{longitudinal\ in}\ D}(1+q_f)/3$ and the last sum is nonnegative. Apply three-factor Hölder using the other three axes. They cover each transverse face twice and each longitudinal face once. Together the two estimates give
$$
 8a^{-1}\lambda^{-n}\exp[-s\max(n/2,2T/3)].                           \tag{4}
$$

For a component reaching a boundary face, take its path of adjacent faces from the marked leaf to the first face with a vertex at coordinate distance at least $r-8$ from the source. Each move stays within one unit cube. Choose an axis of first exit and reverse it if needed. At least $r-14$ intermediate integer layers of this coordinate lie strictly between the two endpoint face centers. Crossing such a layer requires a transverse face on it, because any two longitudinal faces in one 3-cube have the same half-integer coordinate along that axis. Up to the stopping face each of these crossings is at least six vertices away from the lateral boundary. On the transverse 3-dimensional slice the dual edges of the transverse faces of $D$ have even degree at every interior dual vertex by cube parity. Starting from the crossing edge, its component contains a cycle of length at least four or a path to the lateral boundary of length at least four. This proves $T\ge4(r-14)$, using different faces on different layers.

Each face has at most twenty neighbors. A walk around a spanning tree counts at most $400^{n-1}$ connected $n$-face sets containing the marked face. Sum (4) over **whole** components. Up to $n=\lceil16r/3\rceil$ the sum is bounded by $a^{-1}\exp[C_\lambda r-8s(r-14)/3]$ for a constant $C_\lambda$. Above that size sum the geometric tail with ratio $400\lambda^{-1}e^{-s/2}$, eventually less than $1/2$. The cofactor norm bounds every original undivided leaf pair, including at a zero of the Pfaffian. The finite clover coefficients, spatial sums and products with a second integrated column cost at most a polynomial in $N$ by (3) with $H$ empty. Dividing logarithms by $r\log N$, using $\beta=4\log N$ and then taking $\lambda\downarrow0$ proves (2). The [physical Wronskian lower bound][physical] costs $O(N/\beta^{1/64}+\log\beta)$ in its inverse logarithm near zero and [the endpoint limit][endpoint] costs $(2\log(1+1/2592)/3+o(1))N$ at the positive endpoint. These comparisons keep the clocks at $t,t-1,t+1$.

## Both signs after local averaging

Use the [two matched Cartan profiles][cartan] with magnetic half-trace $\cos\theta$, $\theta=2\pi/N^2$, and magnetic clover amplitude $B=2\sin\theta$. The electric pulses have width $k=\lfloor d/2\rfloor$ with $d=\lfloor t/3\rfloor$, start at $0,d,2d,t$ and have signs $(+,-,-,+)$ or $(+,+,-,-)$. Assume $k+2r+5<d$ and $k\ge2$, which holds eventually for $r=\lceil N/\beta\rceil$. Each comparison is integrated over independent translations in the two histories with the corresponding normalized orbit vacuum. The charged direction-three toron may be chosen as in [the original orientation proof][spin], which gives positive Pfaffian at every $-1<m<0$. The neutral propagator and the final normalized readings are independent of that toron.

All plaquette half-traces on these representatives are at least $\cos\theta>0$. In (1) expand each factor other than face $p$ as $\cosh(\beta q_f)(1+z_f\tanh(\beta q_f))$. The sums of sign monomials under uniform link signs are zero or the full group cardinality. The unmarked sum without $p$ is positive, and the corresponding sum with $z_p$ inserted is nonnegative. Adding the $p$ factor consequently gives $\mathbb E z_p\ge\tanh(\beta q_p)>0$. In particular the box-averaged magnetic amplitude at each time is in $[B\tanh(\beta\cos\theta),B]$.

The two representatives have identical half-traces at every face. Their clovers in (1) are spatially constant and neutral in color. In a box meeting just one electric pulse, its width and position relative to the vertex determine every box coupling. Thus the electric amplitude is a sum of four translates of the same nonnegative template with the original four signs. It is supported on $k+1$ vertices per pulse and is strictly positive on the plateau before applying the pulse sign. The magnetic amplitude is a constant (the value with no pulse in the box) plus four translates of the same real correction $u$. Each correction has temporal support of length at most $k+2r+2$. This counts the times for which an electric face of the pulse can lie in the box.

At each lag $t+j$, $j=0,\pm1$, only the first and last supports can overlap in an autocorrelation between two templates: every smaller positive difference of starts is at most $t-d$, and every wrapped difference is at least $N-t$. Hence the electric autocorrelations at the two neighboring lags agree, with common value $X_1$ having the sign of the product of the first and last pulses. In fact $|X_1|\ge B^2\tanh^2(\beta\cos\theta)(k-1)/N$ by the clover overlap in the unmodified template and positivity of each individual leaf. Write $M_0,M_1$ for the magnetic autocorrelations at $t$ and $t+1$, respectively. Expanding the constant background and the four corrections gives the same magnetic autocorrelation at $t-1$ and
$$
 M_0-M_1=\frac{1}{2N}\sum_{j\;{\rm time\ sites}}[u(j+1)-u(j)]^2,\qquad
 M_0,M_1\ge B^2\tanh^2(\beta\cos\theta).
$$
The spatial sum selects the neutral propagator at zero spatial momentum, for which both mixed spin traces vanish. In the [native spin rows][spin] use $M_0$ in the central column and $M_1$ on the two derivative clocks. Let $a=1+m$, $\kappa=(a-a^{-1})/2$, $f=a^{t-1}/(1+a^N)$ and $b=a^{N-t-1}/(1+a^N)$ as in those rows. Here $b$ denotes the backward propagator. The central electric autocorrelation cancels from the denominator. After both independent translation averages, the box numerator and denominator in orbit vacuum units are
$$
 8\kappa^2 X_1 M_1(f^2-b^2),\qquad
 8\kappa X_1 M_0(f^2-b^2),                                             \tag{5}
$$
respectively. The first profile therefore gives a positive numerator and the second a negative one, also at $m=-12/(25\beta)$ and at $m=-1/2592$. Their fitted Ward masses are identical and equal to $\kappa M_1/M_0$.

For $r\ge8$ the quotient error has the stronger bound
$$
 0\le 1-M_1/M_0\le C N^{-96}.
$$
In the positive Cartan lift, deletion of a component of $n$ negative faces costs at most $e^{-2\beta n\cos\theta}$. A component through a clover leaf reaching the box boundary contains at least six faces by its coordinate span. An interior one must meet each of the four distinct 3-cubes incident to that leaf in at least one other face. This gives at least five faces. Its exact extension has even size since each lattice link meets six plaquettes. The size is therefore at least six. The bound $400^{n-1}$ and a geometric sum from $n=6$ show $\Pr(z_p=-1)\le C e^{-12\beta\cos\theta}$. This holds in each translated box and in the pure-magnetic box. Since $1-\cos\theta\le2\pi^2/N^4$, the magnetic amplitude lies between $B(1-C N^{-48})$ and $B$ for large $N$. Adjacent correction values differ by at most $CBN^{-48}$, including at the support boundary. The squared-difference identity gives the claim.

Equations (2) and (5) locate the remaining sign problem. On the running negative interval, a strict margin of the box numerator in physical Wronskian units exceeding the error transfers to the original numerator. Both signs actually occur on the matched orbit laws after the local replacement. The relative weights and cancellations in the unrestricted adjoint-field integral are still needed. At fixed $m=-1/2592$ only the orbit calculation (5) applies here.

[Exact checker](check_open_box_center_ward.py). Distinct internal OpenAI Codex AI reviewer `transfer_review` checked the free-boundary deletion and swap, proved the transverse-layer count and three-axis cost, and checked the Cartan signs, support lengths and quotient bound.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/7edf83203d21f2ba98f3566d86c5d56dca80c5e4
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Reservoir/Norm.lean#L17-L21
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
[clipped]: all_period_clipped_normalization.md
[tilt]: separated_center_ward_covariance.md
[physical]: full_spatial_physical_clock.md
[endpoint]: physical_clock_signed_low_overlap.md
[cartan]: ward_matched_local_windows.md
[spin]: ward_matched_flux_orbits.md
