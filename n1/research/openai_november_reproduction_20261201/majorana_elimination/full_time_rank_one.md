# Rank-one Ward calibration at every physical clock, with full time averaging

Wilson–Majorana B08, [Issue 107][issue], input [3b8a41f0][input]. At every $N=3t\ge36$ and every prescribed $|m|\le1/2592$, an unweighted open event of positive Haar measure for the original gauge–Majorana law has
$$
 P=\det(T,S)=0,\qquad \widehat\delta=\det(C,T)=0,\qquad T\ne0.              \tag{1}
$$
Here $C,T,S$ are the original normalized mass, mixing-current and supercurrent columns, with the identity and temporal-gamma traces and independent histories in each determinant. The event is invariant under the full local gauge group and **all** spatial and temporal translations. Its oriented vacuum is positive. In fact such events realize an open neighborhood of $(0,0)$ in the plane of the two determinants. The earlier [three-field certificate][measured] gives a quantitative rectangle at period 36 with four temporal translations. The present calculation uses the [thermal image sums and all four clover leaves][pulse] at the physical clock on every period.

## A fourth electric pulse

Use spatial momentum $p=2\pi/3$, $s=1+\cos p=1/2$ and the Cartan links of the [original magnetic and electric calculation][gram]. In direction two use the static magnetic profile with amplitude $\varepsilon/(2\sqrt N)$, namely angle increments $\arcsin[(\varepsilon/(2\sqrt N))\sin(pj)]$ in spatial coordinate one. In the temporal link use angle increments $\arcsin[\varepsilon v_i\sin(pj)]$ in spatial coordinate three at time $i$. Start each spatial angle cycle at zero. Every three increments sum to zero. The only nonzero $v_i$ are
$$
 v_0=v_{t+2}=1,\qquad v_{t-2}=b,\qquad v_t=c .
$$
The electric leaf factor on slice $i$ is $(v_i+v_{i-1})/2$. Its full time autocorrelation at lags $t-1,t,t+1$ is respectively $(b+c)/(4N),\ 2c/(4N),\ (1+c)/(4N)$. The early doublet overlaps one end of two late doublets at each outer lag and both ends of the middle doublet at the middle lag. All other pairs and all wrapped pairs are excluded by $N=3t$, $t\ge12$.

Write $a=5/2+m$, $q=e^{-E}$, where $\cosh E=(a^2+1+\sin^2p)/(2a)$, and $y=q^{-1}-q$, $d=2(a-\cosh E)$. Thus $0<q<1$, $d>0$ and $y^2-d^2=3$. Keep the [thermal functions][pole]
$$
 J_u=\frac{q^u-q^{N-u}}{ay(1+q^N)},\qquad
 V_u=\frac{q^u+q^{N-u}}{a(1+q^N)} .
$$
The electric and magnetic planes have disjoint spatial Fourier support, lie in neutral color, and use exactly the free thermal inverse there. Write $k_B=s\varepsilon^2/(4N)$ for the magnetic mean square. At the middle lag the magnetic mass row has direction $(dJ_t,V_t)$, and the electric mass row has direction $(dJ_t,-V_t)$. The electric supercurrent cancels its mixing row. The [centered spin traces][pulse] consequently give
$$
\begin{aligned}
 C &=2k_B\big(dJ_t(1+2c),\ V_t(1-2c)\big),\\
 S+T &=-k_B\big(y^2J_t,\ dV_t\big),\\
 T &=k_B\big(-(1+c)V_{t+1}+(b+c)V_{t-1},             d[(1+c)J_{t+1}-(b+c)J_{t-1}]\big).
\end{aligned}                                                               \tag{2}
$$
Choose $\varepsilon>0$ sufficiently small on the compact parameter neighborhood used below. The original thermal flat matrix has a nonzero floor, and the full Wilson matrix remains invertible along the interpolation from zero pulse. The original Pfaffian continues with positive orientation.

## Two independent variations

Take
$$
 R=\frac{V_tV_{t+1}+y^2J_tJ_{t+1}}{V_tV_{t-1}+y^2J_tJ_{t-1}},
 \qquad c=\frac{y^2-d^2}{2(y^2+d^2)},\qquad b=(1+c)R-c .
$$
The denominator defining $R$ is positive. In (2) the two determinants independent of any division by the Ward denominator are
$$
\begin{aligned}
 P &=k_B^2 d\,(V_tV_{t-1}+y^2J_tJ_{t-1})[(1+c)R-(b+c)],\\
 \det(C,S+T)&=2k_B^2 J_tV_t[(y^2-d^2)-2c(y^2+d^2)] .
\end{aligned}                                                               \tag{3}
$$
They vanish at the indicated $(b,c)$. Their Jacobian in $(b,c)$ is triangular with nonzero diagonal entries. Furthermore
$$
 J_{t+1}V_{t-1}-J_{t-1}V_{t+1}
 =\frac{2q^N(q^2-q^{-2})}{a^2 y(1+q^N)^2}<0 .
$$
Hence the two shifted differences in $T$ cannot vanish together. Since $S+T\ne0$, write $T=k(S+T)$ and $C=j(S+T)$ at this point, where $k\ne0$. Differentiating the determinants here gives
$$
 d\widehat\delta=k\,d\det(C,S+T)-j\,dP .
$$
Thus the Jacobian of the **original** pair $(P,\widehat\delta)$ is also invertible. Both backward temporal images are retained in the strict comparison.

## Original gauge events

The inverse function theorem gives a closed disk centered at $(0,0)$ in the image, with a smooth inverse to fields on that disk. Reduce the disk if needed to keep $T$ nonzero. For each resulting field take the open tube of a fixed small positive radius about its compact gauge and translation orbit in the product bi-invariant metric. The antiperiodic gluino sign moves with a temporal translation and the oriented Pfaffian is invariant. At each fixed $N,m$ choose the radius small enough for all tubes to remain inside the positive-Pfaffian set.

On an invariant tube the normalized integral of each projected column equals the integral of its full orbit average. Those averaged columns are continuous and constant on each center orbit. Uniform continuity on the compact parameter disk ensures that all the conditional columns tend uniformly to (2) as the common radius decreases. For a fixed positive radius their integrals depend continuously on the center: the distance to a compact orbit changes uniformly with the center, and its positive level sets are Haar-null. For the latter property the distance to a closed set on the compact product Riemannian manifold is Lipschitz and has gradient of norm one almost everywhere outside the set, which precludes positive-volume positive level sets. The denominating tube mass is strictly positive.

Use $(P,\widehat\delta)$ of the center field as disk coordinates. Uniformly on its boundary the conditional determinant map is as close to the identity as desired, so its boundary winds once around every point in a sufficiently small concentric disk. A target omitted by the continuous map on the closed disk would have boundary winding zero. This proves (1), retaining the nonzero mixing column, and proves that every real Ward quotient occurs with nonzero denominator of either sign on positive-measure invariant events. The disk and radius may depend on $N,m$. The B08 test uses the unrestricted unit spectator.

The radius can also be chosen so that every event has the same prescribed small physical mass at the given $N,m$. Each orbit has Haar measure zero: its continuous gauge-group dimension is at most $3N^4$ in a link manifold of dimension $12N^4$, and there are finitely many translations. Choose a uniform upper radius as above. Its tube mass has a positive minimum on the parameter disk. For any smaller prescribed positive mass, continuity and strict increase with radius give a unique radius at each center. Every intermediate annulus contains an open set because the ambient manifold is connected and the upper tubes stay proper. Compactness and uniqueness make the chosen radius continuous in the center. The same boundary-degree proof applies.

For fixed $N,m$ there is also an assertion for an **unconditioned draw**. Near the center of the pulse family the two-determinant map on the full gauge manifold is a submersion, since its restriction to the two pulse parameters already has rank two. Local coordinates with the two determinants as their first coordinates and the strictly positive smooth physical density show that the joint pushforward dominates a positive constant times planar Lebesgue measure on a neighborhood of zero. For $m\ge0$ this holds for the original positive law. For negative $m$ it holds for the positive-Pfaffian part of the physical measure and for its absolute variation. With any fixed finite number of independent draws, the same calculation on their coincident pulse path proves the statement for the two determinants of their averaged columns. The constants depend on the sample size and the finite lattice.

## Including every fundamental center lift

At the physical stiffness $\beta=4\log N$, the open events in (1) and the events realizing an open neighborhood of determinant targets can simultaneously be invariant under independent sign flips of **every fundamental link**. Use $\varepsilon=2^{-100N}$. In this section divide all columns by $\varepsilon^2$ and their determinants by $\varepsilon^4$, so that the coefficient $k_B$ in (2) becomes $1/(8N)$. These positive factors preserve rank and map open neighborhoods of the origin to open neighborhoods.

Let $c_*$ be the value of $c$ in (3). On the closed rectangle
$$
 x=b+c-(1+c)R,\qquad z=c-c_*,\qquad
 |x|\le 2^{-15}q^t,\qquad |z|\le 2^{-8},
$$
the cap gives $2<a<3$, $1/4<q<1/2$, $2/3<d<4$ and $3/2<y<4$. For the bounds on $q$, compare $\cosh E$ at $12/5<a<13/5$ with $5/4$ and $17/8$. Hence $3/64<c_*<1/2$. Substitution of the two images into (3) gives
$$
 R=\frac{q^2+q^{2t}}{1+q^{2t+2}}<1/2,\qquad
 \left.T\right|_{x=0}=
 \frac{(1+c)q^t(1+q^2)}{1+q^{2t+2}}\,(S+T).
$$
In particular $0<c<1$ and $|b|<1$ throughout the rectangle. The image prefactor $1/[ay(1+q^N)]$ exceeds $1/24$, giving $J_t>q^t/32$, $V_t>q^t/16$, $V_{t-1}>V_t$ and $V_{t-1}<32q^t$. By (3), the absolute slopes in $x$ of $P$ and in $z$ of $\det(C,S+T)$ both exceed $2^{-16}q^{2t}/N^2$. The respective face magnitudes therefore exceed $2^{-31}q^{3t}/N^2$, with opposite signs on opposite faces. On $x=0$ the displayed coefficient multiplying $S+T$ is greater than $q^t$. Varying $x$ adds $xV_{t-1}/(8N)$ to $T_1$. Throughout the rectangle,
$$
 (S+T)_1<-2^{-10}q^t/N,\qquad T_1<-2^{-10}q^{2t}/N .                  \tag{4}
$$

For the [flat fiber of fundamental lifts][center], let $\xi_f$ denote the sign of the plaquette $f$ and $\kappa$ its Wilson mean. The relative price of a negative face is $N^{-8}$, giving $\kappa>1/2$. The cited two-replica bound gives $|\mathbb E(\xi_f\xi_{f'})-\kappa^2|\le(240N^{-8})^{t-1}$ between any source and sink leaves at the three lags. Each leaf on the pulse field acquires its own $\xi_f$. Every lift gives the same adjoint propagator and Pfaffian. The static magnetic plane and single electric plane are the only two planes with nonzero plaquette price at the fundamental representative. Their prices are at most $1-\sqrt{1-\varepsilon^2}\le\varepsilon^2$ per face, also on the fourth pulse. The signed change of action before multiplication by $\beta$ is therefore at most $2N^4\varepsilon^2$ in absolute value on **each** lift. Normalization changes each flat-fiber probability by relative error at most $e^{4\beta N^4\varepsilon^2}-1<64N^5\varepsilon^2$. Thus the leaf-pair error at finite amplitude is at most
$$
 \Delta=(240N^{-8})^{t-1}+64N^5\varepsilon^2 .
$$

Each term has leaf magnitude at most one in $\varepsilon$ units. The neutral thermal inverse has norm at most $N$ on the cap, spin traces cost four, each endpoint has at most 24 leaves, and the spatial sink has $N^3$ sites. The source average and centered difference each have total absolute weight one. Consequently every component of $C,T,S$ on a lift is bounded by $2^{12}N^5$, also before time averaging. Each component of its Wilson lift mean differs from $\kappa^2$ times the fundamental representative by at most $2^{12}N^5\Delta$. The bound for $S+T$ doubles. Expanding the two products in each determinant bounds the error against $\kappa^4$ times (3) by
$$
 16(2^{12}N^5)^2\Delta=2^{28}N^{10}\Delta
 <2^{-50}4^{-4t}/N .                                                     \tag{5}
$$
Indeed $240/N^8<2^{-32}(36/N)^8$, $36^{11}<2^{57}$ and $N^{16}\le2^{4N}$. After multiplication by $2^{50+8t}N$, the two summands on the left are bounded above by $2^{167-24t}$ and $2^{84+8t-196N}$, whose sum is less than one for $t\ge12$. Since $Nq^t<3t/2^t<1$, (5) is smaller than the face margins after multiplication by $\kappa^4>1/16$, and also smaller than the two component margins in (4) after multiplication by $\kappa^2$. The pulse remains in the positive-Pfaffian region. The free thermal inverse is bounded by $N$ throughout the cap and the two nonidentity link directions perturb the Wilson matrix by at most $32\varepsilon<1/N$ along the path from the flat field. Center flips preserve that matrix.

Take tubes around the compact orbit under local gauge transformations, translations and all link signs. The normalized tube row is the integral of the **group average of the row times the Wilson density and Pfaffian**, divided by the integral of the group average of the density and Pfaffian. This follows from product Haar invariance of both the tube and the change of variables. At the generating field the quotient is exactly the Wilson-weighted lift mean of the full-origin row. The group-averaged integrands are continuous and invariant, and the averaged density is strictly positive throughout a common small neighborhood of this compact family. Uniform continuity then gives uniform convergence of the tube rows to these lift means as the radius decreases. The earlier distance-level argument gives continuity in $(x,z)$ at fixed radius. Choose the radius so the face signs and both component signs persist. The equal-mass choice above also applies, since adding finitely many sign flips preserves zero Haar mass of the orbit.

For these tube columns the determinant identity
$$
 \widehat\delta
 =\frac{T_1}{(S+T)_1}\det(C,S+T)
  -\frac{C_1}{(S+T)_1}P
$$
holds throughout the rectangle. The tube radius can preserve face magnitudes greater than $2^{-37}q^{3t}/N^2$ and $|T_1|>2^{-14}q^{2t}/N$ by (4), (5). Also $J_t<q^t$, so (2) gives $|C_1|<3q^t/N$ and $|(S+T)_1|<2q^t/N$ at the fundamental representative. After the lift and tube errors both magnitudes are below $4q^t/N$. To prescribe $(P,\widehat\delta)=(u,v)$ in the scaled units, use the two continuous functions $P-u$ and $\det(C,S+T)-[v(S+T)_1+uC_1]/T_1$. The latter shift costs at most $2^{16}q^{-t}(|u|+|v|)$. Both opposite-face signs persist for $|u|+|v|\le 2^{-55}q^{4t}/N^2$. Poincaré–Miranda gives a common zero, and $T_1<0$ gives exact rank one at $u=v=0$. In the original units the realized targets therefore contain
$$
 |P|+|\widehat\delta|\le 2^{-55}\varepsilon^4 q^{4t}/N^2 .
$$
The construction includes the original Wilson probabilities of all lifts in each of the two independent histories. The unrestricted negative Ward endpoint remains open.

[Autocorrelation, thermal-image, Jacobian and center-error replay](check_full_time_rank_one.py). OpenAI Codex calculation. Internal OpenAI Codex reviewer `scope_review` checked the pulse lags, relative spin signs, original Jacobian and invariant tube construction, then derived the all-lifts extension.

[center]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/center_covariance.md

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/3b8a41f0ac63ea251f137d538906014e07d44d12
[measured]: rhmc_ward_rank_one.md
[pole]: ward_gauge_poles.md
[gram]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/ward_gram.md
[pulse]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/pulse_orbit_mass.md
