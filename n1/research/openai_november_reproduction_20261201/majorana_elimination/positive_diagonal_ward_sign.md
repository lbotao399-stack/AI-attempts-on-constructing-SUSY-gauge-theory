# Negative Ward signal from eight positive diagonal current readings

Wilson–Majorana B08.3.3, [Issue 107][issue], input [81d22100][input]. Use the original [physical electric and magnetic transfer matrices][transfer] and the November [comparison of marked readings in their own vacuum][su5]. The mass, all links and both physical histories are those of the [three-reading sign theorem][three]. Here the input consists of diagonal matrix elements of the two unmixed currents.

Use $G_+(t)$ and the entrywise conjugate of $G_-(t)$ in the common electric–magnetic basis. For each spin $\sigma$, write $e_\sigma,b_\sigma,x_\sigma$ for the centered time derivatives at $t$ of its electric diagonal, magnetic diagonal, and real electric–magnetic cross entry, respectively. The physical Ward identity in [the original spin ordering][spin] expands to
$$
 \frac{P}{2Z_m^2}=b_+ e_--b_- e_+
 +(e_--b_-)x_+ +(b_+-e_+)x_- .
 \tag{1}
$$
Indeed the full spin slope is $e_\sigma+b_\sigma+2x_\sigma$ and the electric–full slope is $e_\sigma+x_\sigma$. The two quadratic cross terms cancel in their determinant.

At the two neighboring cuts $t+j$, $j=-1,1$, the [physical selfcorrelations][transfer] $G_{\sigma,EE}(t+j),G_{\sigma,BB}(t+j)$ are nonnegative. Positivity of the two by two Gram gives
$$
 |x_\sigma|\le \frac12\sum_{\substack{j\in\{-1,1\}\\\mathrm{neighboring\ clocks}}}
      \sqrt{G_{\sigma,EE}(t+j)\,G_{\sigma,BB}(t+j)} .
 \tag{2}
$$
Use (2) multiplied by $|e_--b_-|$ for the positive spin and by $|b_+-e_+|$ for the negative spin in (1). Adding both radii to $b_+e_--b_-e_+$ gives an upper bound for the original signed numerator divided by $2Z_m^2$. All eight inputs are positive-form readings. A negative upper endpoint suffices at either sign of the Ward denominator.

For an explicit tolerance suppose the positive-spin magnetic diagonal is at most $\epsilon^2$ times its electric diagonal at both neighboring clocks, and the negative-spin electric diagonal is at most $\epsilon^2$ times its magnetic diagonal there. Let $A$ be the mean of the two positive-spin electric diagonals and $B$ the mean of the two negative-spin magnetic diagonals. Suppose $A,B>0$, $-e_+\ge\eta A$, $-b_-\ge\eta B$, $0<\eta\le1$. Then
$$
 |x_+|\le\epsilon A,\quad |x_-|\le\epsilon B,\quad
 |b_+|\le\epsilon^2 A,\quad |e_-|\le\epsilon^2 B .
$$
Substitution in (1) gives the cutoff-explicit bound
$$
 \frac{P}{2Z_m^2 e_+ b_-}
 \le -1+\frac{2\epsilon}{\eta}+
             \frac{2\epsilon^3+\epsilon^4}{\eta^2}
 \le -\frac{119}{256}\qquad (0\le\epsilon\le\eta/4).                \tag{3}
$$
The last inequality uses $1/2+1/32+1/256=137/256$.

The [complete free Wilson–Maxwell comparison][free] satisfies (3) at each fixed $m=-d$, $0<d\le1/2592$, and all sufficiently large admitted periods. Its nonleading diagonals at the two neighbors are at most $C_d/N^2$ times the corresponding leading ones. For each leading diagonal the average of the two neighboring readings divided by its central reading tends to $\cosh[-\log(1-d)]$. Its negative centered slope in the same units tends to $\sinh[-\log(1-d)]$. In the pole formula these two factors on a thermal arc are $\cosh(E_{\rm f}\pm\omega)$ and $\sinh(E_{\rm f}\pm\omega)$; on each fixed spatial mode they have the stated limits, with the summable majorant in the cited calculation. The zero-spatial electric term has both factors exactly on the forward arc. Thus one may use $\eta=\tfrac12\tanh[-\log(1-d)]$ eventually. Uniform interacting control of these eight readings remains a supplier.

## Test on the archived running-mass fields

In the [thermal-seam archive][archive], take the original probe origin zero and the negative running valence mass specified there. The old cold and hot Wilson backgrounds give the following outward bounds for a single required magnetic diagonal at the earlier clock:
$$
\begin{array}{c|c|r|r}
 N &\sigma &10^{12}G_{\sigma,BB}(t-1)\ \mathrm{cold}
           &10^{12}G_{\sigma,BB}(t-1)\ \mathrm{hot}\\\hline
45 &- &[-5124,-5111]&[-510343,-510331]\\
48 &+ &[-56313,-56295]&[-56904,-56887].
\end{array}
$$
Every convex mixture of the two stored readings at each of these periods has a strictly negative value in that coordinate. Its deviation from the corresponding unrestricted positive reading is at least $5111/10^{12}$ at period 45 and $56295/10^{12}$ at period 48. These fields, masses and fixed origins differ from the all-origin RHMC calibration at period 36. The [exact interval replay][replay] checks the signs and bounds against the archived solver output.

## A common positive measure at both neighboring clocks

Put $n=N-2t>2$, $q=e^{-E}$ for signed transition energy $E$ and $h=N/2-t$. Multiply the real part of the physical midpoint measure by $q^{-1}e^{hE}$, retaining positivity on the real electric–magnetic source plane. For either diagonal let $M_j$ be its integral against $q^j$. The eight inputs give, in each plane, exactly
$$
 M_0=G_+(t-1),\quad M_2=G_+(t+1),\quad
 M_n=G_-(t+1),\quad M_{n+2}=G_-(t-1).
$$
Hölder's inequality implies
$$
 M_2^n\le M_0^{n-2}M_n^2,\qquad M_n^n\le M_2^2 M_{n+2}^{n-2}.
 \tag{4}
$$
For positive values both strict inequalities suffice for a finite positive moment model of that diagonal. Divide by $M_0$ and put $x=q^2$, $\alpha=n/2$. Fix the first moment $m_1$ and $\alpha$ moment $m_\alpha>m_1^\alpha$. Take two points $0\le a<m_1<b$, with their probabilities fixed by their mean $m_1$. Their $\alpha$ moment is
$$
 a^\alpha+(m_1-a)(b^\alpha-a^\alpha)/(b-a).
$$
Strict convexity makes this continuous and strictly increasing from $m_1^\alpha$ to infinity in $b$, so the unique $b$ depends continuously on $a$. At $a=0$ the next moment equals $m_1(m_\alpha/m_1)^{\alpha/(\alpha-1)}$. As $a$ increases to $m_1$, $b$ tends to infinity, and the upper atom's contribution to the $\alpha$ moment tends to $m_\alpha-m_1^\alpha>0$. Its contribution to the next moment diverges. Continuity realizes every strictly larger next moment at $a>0$. For $q>0$ equality in either Hölder bound requires one energy and equality in both. A zero moment requires all four to vanish. Using the union of the two diagonal supports with positive semidefinite diagonal matrix weights realizes any two admissible diagonal lists at these clocks. This fits at most four energies at the level of the projected data.

At the negative running masses in the archived pair at each period, widen each of the eight coordinates by the amount in this table. Even these enlarged data violate positivity or (4) for every cold/hot mixing fraction:
$$
 \begin{array}{c|r}
 N & 10^{12}\ \mathrm{allowed\ deviation\ per\ coordinate}\\\hline
 36 &17563\\45 &12891\\48 &56295
 \end{array}
$$
The [dyadic replay][replay] covers the entire unit interval by its 64 closed bins of width $1/64$. On each bin it bounds every affine reading by its two endpoint intervals, adds the allowance, and uses the monotonicity of the powers of nonnegative numbers in (4). In particular even the pair at period 36, where some mixtures have eight positive numbers, misses the physical moment set by the stated amount.

## A polynomial certificate for the numerator from the same eight readings

For the two by two moment measure just defined, write $S_j$ for its matrix integral against $q^j$. In (1) the part depending on mixed readings is half the integral of
$$
 K(q)=(e_--b_-)(q^2-1)+(b_+-e_+)(q^n-q^{n+2})
$$
against the real off-diagonal measure. Choose real polynomials $A,B$ supported on powers $0,2,n,n+2$. If $A\ge0$, $B\ge0$ and $16AB-K^2\ge0$ on $q\ge0$, the symmetric matrix with diagonals $A,B$ and off-diagonal $-K/4$ is positive semidefinite there. Integrating its trace pairing with the positive measure gives
$$
 \frac{P}{2Z_m^2}\le b_+e_--b_-e_+
  +\sum_{\substack{j\in\{0,2,n,n+2\}\\\mathrm{moment\ orders}}}
     \big([q^j]A\,(S_j)_{EE}+[q^j]B\,(S_j)_{BB}\big).
 \tag{5}
$$
Here $[q^j]$ takes the monomial coefficient. For rational data the three polynomial signs can be checked by exact real-root counts. The same certificate bounds an interval of readings if its polynomial inequalities hold for every derivative coefficient in the interval, and the right side of (5) has a negative upper bound.

For an exact replay at $n=12$ take the diagonal moment lists $M_j=(3/4)^j$ in the electric plane and $M_j=(4/3)^j$ in the magnetic plane. These are analytic test inputs. Use
$$
 A(q)=4(q^2-(3/4)^2)(q^{12}-(3/4)^{12})+(1+q^{14})/32 ,
$$
and use the same expression with $4/3$ in place of $3/4$ for $B(q)$. Both are strictly positive for $q\ge0$ since the two ordered differences have the same sign. The [rational replay](check_positive_diagonal_ward_sign.py) gives no nonnegative root of $16AB-K^2$, positive constant term, and
$$
 \frac{P}{2Z_m^2}\le-\frac{35579170732795975}{41085390865563648}.
$$
The upper endpoint from (2) is positive on these same eight readings. Estimate (5) uses the common temporal measure across both spins.

## Sharp upper bound at fixed diagonal readings

Fix the eight diagonals and hence the polynomial $K$ in (5). For two strict positive moment lists satisfying (4) strictly, the infimum of the right side of (5) over its polynomial prices is the supremum of $P/(2Z_m^2)$ over all positive real midpoint measures with those exact moments. The polynomial minimum is attained. Any strict negative upper bound has a rational polynomial certificate when the data are rational.

Indeed, divide the moments and mixed objective of each unit real rank-one atom at $q$ by $1+q^{n+2}$. The nine resulting real coordinates extend continuously to $0$ and $+\infty$. Their four diagonal coordinates of orders zero and $n+2$ sum to one. Their convex hull is compact, and its cone is closed. A positive matrix measure gives a point in this cone by taking its trace as scalar measure and spectrally decomposing the positive matrix density. Conversely finite conic combinations give matrix atoms at the compactified energies. The sum of the four coordinates fixes the total normalized atom weight, so the maximum mixed objective at fixed data is attained.

As a function of the eight diagonal coordinates this maximum, with $K$ frozen, is finite, concave and positively homogeneous. The strict scalar inequalities persist on an open neighborhood of the given coordinates. The two-atom construction after (4) realizes that entire neighborhood by diagonal measures. Thus the concave maximum has a supporting linear functional there. Homogeneity makes the supporting affine function linear and equal to the maximum at the given point. Its eight coefficients are precisely those of $A,B$. Domination on each real rank-one atom is equivalent to $A,B\ge0$, $16AB\ge K^2$ on the half-line. This proves attainment in the compact problem.

To recover the exact prescribed moments with strictly positive finite $q$, move any endpoint atoms of a finite compact maximizer to $u$ and $1/u$, with $u\downarrow0$, preserving their normalized weights and directions. Write $d$ for the eight input coordinates and $d'$ for the eight perturbed ones. Choose $s\downarrow0$ with $\|d'-d\|/s\to0$. The vector $d+(1-s)(d-d')/s$ then satisfies (4) strictly in both planes. Give its diagonal realization weight $s$, and the moved measure weight $1-s$. Their combined vector is $d$ exactly. The correction has zero mixed objective and the moved objective tends to the optimum.

For a strict upper bound at rational data, adding a sufficiently small positive rational multiple of $1+q^{n+2}$ to both price diagonals preserves the strict bound. After division by $1+q^{n+2}$ it gives a uniform positive eigenvalue margin. Each normalized monomial in (5) is at most one, so rational rounding of the coefficients preserves both strict inequalities. Reversing the magnetic source changes the sign of the mixed part at fixed diagonals. The same optimization bounds both ends.

In the preceding two-energy example each scalar list saturates (4). The diagonal measures are concentrated at distinct points and positivity forces the mixed measure to vanish. The exact value is
$$
 \frac{P}{2Z_m^2}=b_+e_--b_-e_+=-\frac{13778434811534575}{5135673858195456}.
$$
Any price attaining this value would have $A(3/4)=B(4/3)=0$, forcing $K$ to vanish at both nodes. At each node $K=-13778434811534575/2567836929097728$. Thus the attainment assertion uses its interior hypothesis.

## An open set of eight readings with a certified negative numerator

Allow every diagonal coordinate of the same example to vary independently by at most $1/1024$. Each slope changes by at most $1/1024$. The change of $K(q)$ is bounded in absolute value by $(2/1024)(1+q^2+q^{12}+q^{14})$. Add $(1+q^2+q^{12}+q^{14})/2048$ to both original price diagonals. This compensates the change of the off-diagonal entry $-K/4$ throughout the half-line.

The right side of (5) for these fixed enlarged prices is affine in each of the eight inputs separately. Its maximum over the closed box is its maximum over the 256 corners. The exact replay gives, for every physically realizable point of the box,
$$
 \frac{P}{2Z_m^2}\le-\frac{197322696728696209}{438244169232678912}<-\frac9{20}.
$$
The box contains interior data. Transfer a fraction $1/131072$ of each unit diagonal mass to the other node. Both lists then satisfy (4) strictly, and every coordinate changes by less than $1/1024$. This exhibits a stable sign from eight positive selfcorrelations. Locating the interacting Wilson diagonals still requires estimates on their original law.

## A three-clock test on both running masses and both stored origins

The central clock gives an additional measured matrix $S_{n+1}=\operatorname{Re}G_-(t)$ in the reversed spin. On the real electric–magnetic plane, for real source columns $u,v$, positivity of the common midpoint measure gives
$$
 u^{\mathsf T}S_n u+
 u^{\mathsf T}(S_{n+1}+S_{n+1}^{\mathsf T})v+
 v^{\mathsf T}S_{n+2}v
 =\int q^n(u+qv)^{\mathsf T}\,dS(q)\,(u+qv)\ge0 .
$$
Here $S_n,S_{n+2}$ are the real reversed-spin readings at $t+1,t-1$, respectively, and $dS$ is the positive matrix measure used in (5). At these finite cutoffs the two running masses have $m>-1$, so the Wilson hopping parameter $1/[2(4+m)]$ is below $1/6$, the spatial transfer positivity threshold. For odd $N$ the [original midpoint representation][transfer] uses the same positive transfer powers. For a conditional field use both ordered real off-diagonal entries in this expression. Its coefficient on each ordered entry agrees with the coefficient on its transpose.

Apply the same square at each period to all eight choices of the bare mass $m=\pm3/(25\log N)$, the cold or hot field, and the source time origin 0 or 1. Use the thermal seam in both [the original archive][archive] and [the translated archive](winding_origin1.json.xz). The last column is an outward upper bound on the square divided by the sum of the absolute coefficients on its ordered entries.
$$
\begin{array}{c|rr|rr|r|r}
 N&u_E&u_B&v_E&v_B&\text{sum of absolute coefficients}&10^{12}\,\text{upper bound}\\\hline
 36&1&0&-1&3&25&-36087\\
 45&2&-4&1&-4&121&-9423\\
 48&2&1&-1&-1&25&-1647
\end{array}
$$
Linearity extends each bound to every convex mixture of its eight inputs. At each period, at least one real current entry of every such mixture differs from the corresponding physical thermal reading by at least the absolute value in the last column times $10^{-12}$. The conclusion also holds with either mass fixed before mixing. The [rational check](check_ward_neighbor_squares.py) reuses the authenticated headers at both origins and the interval endpoints for the ordered matrix entries.

### Both signs in the unrestricted gauge integral

At each of the six period–mass pairs above, let $F(U)$ be the real three-clock square on a gauge field $U$, divided by the sum of absolute coefficients in the table. Fix either measured origin. Write $p_m(U)$ for the Wilson–Majorana Pfaffian, $E(U)$ for the Wilson plaquette action without its coupling, $dU$ for product Haar probability, and $V=N^4$. At singular fields use the undivided cofactor $p_mF$, which extends polynomially. For $x_+=\max(x,0)$ and $x_-=\max(-x,0)$, put $b$ equal to the absolute upper bound from the table in physical units. Then **both signs** of this marked density have a strictly positive integrated weight. With $r=2^{-60}$,
$$
 \frac{1}{Z_m}\int e^{-\beta E(U)}[p_m(U)F(U)]_{\pm}\,dU
 \ \ge\ (b-2^{-33})\,1664^{-6V}\left(\frac{r^3}{24}\right)^{3V+1}
 \begin{cases}N^{-24V},&N=36,48,\\ N^{-24V-192N^3},&N=45.\end{cases}
$$

Take the product of fundamental link balls of operator-norm radius $r$ about either measured field, using its normalized unit quaternions. The least stored kinetic floor minus the largest absolute mass in its certified interval exceeds $1/64$. A fundamental link change of at most $r$ changes its adjoint rotation by at most $2r$. The eight projected unit hops therefore change $D_m$ by at most $16r$ in operator norm. Throughout the ball the Hermitian part stays above $1/128$ and $\|D_m^{-1}\|\le128$.

Each plane source or sink contains three spin blades of norm one. Each clover color vector has length at most two and changes by at most $8r$, since its four half-weighted plaquettes each change by at most $4r$. Dividing both spatial slice factors by $N^{3/2}$ retains the original product of the summed sink and averaged source. Their individual norms are at most 6 and their changes at most $24r$. The resolvent identity and the two external spin columns bound the change of each ordered entry by
$$
 2\big[2\cdot24\cdot6\cdot128+36\cdot128^2\cdot16\big]r
 =18948096r<2^{27}r=2^{-33}.
$$
Thus $F\le-b+2^{-33}$ throughout the ball. Increasing the mass to positive mass preserves accretivity, so the standard positive orientation gives $p_m\ge128^{-6V}$ there. Globally $\|D_m\|\le |4+m|+8<13$ and $0<Z_m\le13^{6V}$.

For even $N$, label the four directions in order and multiply each fundamental link in direction $\mu$ by $(-1)^{x_1+\cdots+x_{\mu-1}}$, where the $x_i$ are its site coordinates. This is periodic and flips every plaquette sign. Both clovers reverse, while the adjoint Wilson matrix is fixed, so $p_mF$ is invariant and the two gauge actions sum to $12V$. Haar invariance and convexity allow the pointwise averaged Boltzmann weight, at least $e^{-6\beta V}$, inside the original integral.

For odd $N$, keep the links based in each of the four marked time slices and their neighboring slices fixed. They occupy at most eight time layers and contain every oriented clover leaf at the four source and sink times. Average independent fundamental center signs on every other link. Each plaquette using a free link has zero mean signed trace. At most $48N^3$ plaquettes have all links fixed, since their positively oriented base link lies on a fixed layer. The mean action is at most $6V+48N^3$ and the averaged Boltzmann weight is at least $e^{-\beta(6V+48N^3)}$. These transformations preserve each marked entry and its Pfaffian.

The square is gauge invariant. Tree gauge fixes $V-1$ links to the identity by successive Haar changes of variables. The remaining $3V+1$ links carry product Haar probability, and the same ball calculation applies about the tree-gauged field. Each Haar ball contains the polar-angle cap of mass $(2/\pi)\int_0^r\sin^2\theta\,d\theta\ge8r^3/(3\pi^3)>r^3/24$. Restrict the negative-part integral to this product ball and set $\beta=4\log N$. The positive-part integral dominates the negative-part integral by the physical transfer inequality. This is a finite-volume bound on cancellations of a current cofactor at the two running endpoints. The sign of the Ward determinant at the prescribed coupling remains open.

Human operator Li Botao. OpenAI Codex calculation. Distinct internal OpenAI Codex reviewer transfer_review checked the native expansion, the neighboring-clock bounds and the polynomial certificate. Internal OpenAI Codex reviewer scope_review checked the moment ordering and interval exclusions and supplied the two-atom sufficiency proof. Internal OpenAI Codex reviewer transfer_review checked the sharp upper bound, exact-moment recovery and the boundary nonattainment calculation and independently replayed all 24 three-clock squares and verified the following Haar-neighborhood bound.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/81d22100b304db9bef64497cbdbdd2245e2f81ef
[transfer]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/physical_ward_secants.md#opposite-orientations-in-one-physical-transfer-measure
[spin]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/positive_mass_spin_order.md#original-two-spin-algebra
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L50-L77
[three]: three_readings_negative_ward_signal.md
[free]: finite_thermal_negative_ward.md
[archive]: cluster_seams.md
[replay]: check_matched_seams.py
