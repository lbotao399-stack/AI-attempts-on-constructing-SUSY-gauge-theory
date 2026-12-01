# The first retained fermion carries the long-distance Ward rows

Issue 149, Wilson–Majorana B08.3, Li Botao and OpenAI Codex. Input `1dec2f734acd24323f1c1f3977eba4dd7d88e57f`. Use the first original ratio-three fermion block on the fine thermal lattice. At separation $t=N/3$, keep the physical Wilson sea and transport both original four-leaf clover sources to the first retained fermion. Dropping the direct fine contact in this exact transformation changes both signed two-history Ward products by an exponentially small amount **in the original Wronskian units** at either running mass and at the fixed positive endpoint.

**The undivided coefficient.** Write $D=D_W(m)$ for the fine Wilson matrix, $Q=Q_1$ for the first centered all-shortest-path block, $L=D+Q^*Q$, $G=L^{-1}$ and $D_1=3I-3QGQ^*$ for the first retained matrix. For each of these site spaces use its own charge $C$ and write $P_D=\operatorname{Pf}(CD)/\operatorname{Pf}(C)$, with the same rule for $L,D_1$. The charge-stripped two-row coefficient $P_DD^{-1}$ denotes the continuous complementary Pfaffian matrix at a zero. Let $V_c$ count the first coarse sites. The [original Gaussian identities, (6)–(8)][block] give
$$
 P_DD^{-1}
 = P_D G+
   3^{1-6V_c}P_L\,GQ^*(P_{D_1}D_1^{-1})QG.                              \tag{1}
$$
The Berezin translation only requires that $Q$ preserve the site charge pairing in the adjoint relation for its transpose. It uses no identity $QQ^*=I$. Thus it also applies to the centered shortest-path average used here. Indeed $P_D=3^{-6V_c}P_LP_{D_1}$ and the inverse identity gives (1) at nonsingular $D$. For a fixed field, the determinant of $D$ as a function of mass is a monic polynomial. Continuity from nonsingular masses gives (1) through each zero wherever $L$ stays invertible. The inverse in the first coarse cofactor is interpreted in exactly the same complementary sense. The sink row multiplies $GQ^*$ from the left and the source column is multiplied by $QG$ from the left. This preserves ordering even when $G$ is not self-adjoint. Both terms carry the original spin and charge readouts. Gauge integrations and any common October likelihood are applied after (1).

**Time decay of the contact.** On the full mass cap $|m|\le1/2592$, the [first-cell path estimate](rare_localization_review.md) gives $\operatorname{Re}L\succeq gI$, $g=2/49-1/2592=5135/127008$. In this paragraph $g$ is the first-lift floor. Let $f$ be the periodic distance of the fine time coordinate from the gluino source sheet. Conjugate $L$ by $e^{af}$ for $a>0$. Spatial Wilson terms commute with the weight. The two directed temporal shifts act on orthogonal temporal spin spaces with unitary fine transport, so the norm of their combined change is at most $e^a-1$.

Each block of $Q^*Q$ is a positive contraction, supported within a single three-cell. The variation of $f$ there is at most two even across the temporal seam. On each such block subtract the midpoint of the range of $af$ and write $K$ for the remaining real diagonal matrix, with $\|K\|\le a$. On a self-adjoint matrix $B=Q^*Q$ the Hermitian part of $e^K B e^{-K}$ is the even commutator series. Since all nonconstant commutators annihilate the identity and $\|B-I/2\|\le1/2$,
$$
 \|\operatorname{Re}(e^K B e^{-K})-B\|
 \le\tfrac12[\cosh(2a)-1]=\sinh^2 a .
$$
In detail, $r$ repeated commutators with $K$ cost at most $(2a)^r\|B-I/2\|$. The bound for general positive contractions is attained on the two-site projection $\tfrac12\left(\begin{smallmatrix}1&1\\1&1\end{smallmatrix}\right)$ and $K=\operatorname{diag}(a,-a)$. Hence at $a=\log(27/26)$ the tilted real floor is at least
$$
 g-\frac1{26}-\left(\frac{53}{1404}\right)^2=\frac{105085}{193179168}>0 .
$$
Between two complete time sheets at periodic distance $u$, the norm of $G$ is bounded by the reciprocal of this floor times $e^{-au}$. This includes the physical antiperiodic shift and every original fine field.

The [independent first-cell calculation](first_coarse_ward_review.md) improves the slope to $a=\log(51/49)$. It keeps the probabilities that two consecutive path increments are both present, giving the first-cell variance constant $47/2$. At $c=2/47$ this retains the positive Gram with coefficient $1-c$. The three equal temporal layers then give the positive tilted floor
$$
 c-1/2592-(e^a-1)-\tfrac23\sinh^2a
       -\frac{c}{1-c}(\cosh a-1)^2=4438159/15654135840 .
$$
Use this larger $a$ in the contact estimate below.

**The two independent histories.** Use the second term of (1) in every one of the six real Ward rows at its own separation $t,t-1,t+1$. Denote the resulting numerator and fitting determinant by $P_{\rm coarse}$ and $\widehat\delta_{\rm coarse}$. They still integrate the full original field, both clovers and each independent history with its own source rows. Their sum of absolute differences from $P,\widehat\delta$, divided by the square of the unobserved signed vacuum $Z_m$, is at most a polynomial in $N,\beta$ times $e^{-(a+M)t}$. Here $M=\log(2593/2592)$ at $m=1/2592$ and $M=0$ at $m=\pm12/(25\beta)$, with $\beta=4\log N/K_0$ and fixed coupling coefficient $K_0>0$.

In fact each contact term in vacuum units costs at most a polynomial times $e^{-at}Z_{\rm abs}/Z_m$ by the fieldwise sheet bound. The clover matrices are bounded, the sheet sum costs at most a power of $N$, and the shifts of the centered difference cost at most $e^a$. At positive mass the vacuum is positive and every full row costs a polynomial times $e^{-Mt}$ by the [fine temporal inverse bound](forward_spin_sources.md). At both running masses the [bare angular estimate](observed_bare_angular.md) applies also with the final links integrated. The absolute-to-signed vacuum ratio is bounded and the undivided full rows in vacuum units cost at most a polynomial. Each coarse row differs from its full row by the estimated contact. In each product subtract one row at a time on the two independent histories, using $a>M$. This proves the stated error. At an allowed prescription of [terminal products or links](observed_bare_angular.md), the same vacuum-unit error uses the two respective signed vacuum densities and the original fixed point source.

In the unrestricted experiment write $\mathcal W(t)$ for the positive two-plane Wronskian built from the two centered spin Gram matrices in the original vacuum units. Its least eigenvalue has logarithm divided by $N$ tending to $-2M/3$ on the relevant refinements, including zero at either running mass. [Physical Wronskian][wronskian] · [All-period angular extension][angular] Consequently
$$
 \limsup_{N\to\infty}\frac1N
 \log\!\left(
 \frac{|P-P_{\rm coarse}|+
       |\widehat\delta-\widehat\delta_{\rm coarse}|}
      {Z_m^2\lambda_{\min}\mathcal W(N/3)}\right)
 \le -\frac{\log(51/49)-M}{3}<0 .                                       \tag{2}
$$
Equation (1) leaves the transported source weights on the first retained field. Their signed electric and magnetic combination at $N/3$ remains the endpoint question. An arbitrary prescribed terminal field need not possess the unrestricted transfer representation used to divide by $\lambda_{\min}\mathcal W$ in (2).

[block]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1dec2f734acd24323f1c1f3977eba4dd7d88e57f/n1/research/stage30_20261124/wilson/exact_blocking.md
[wronskian]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/physical_ward_secants.md
[angular]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/all_period_angular_ward.md
