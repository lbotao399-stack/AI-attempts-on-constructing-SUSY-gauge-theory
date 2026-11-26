# Persistence of a conditional Ward sign under a change of outgoing links

At one October $SU(2)$ step let $z=\beta\,\mathrm{penalty}$ be its original noise stiffness. For outgoing links $V,W$ define their weighted displacement by the sum of the Euclidean chord lengths of the unit quaternions,
$$
 |z|\sum_{\substack{e\in E\text{ of the coarse lattice}\\\mathrm{links}}}\|V_e-W_e\| .
 \tag{1}
$$
Write $d$ for the value of (1). For a tagged prediction $Q$, the log of the noise at $V$ divided by the noise at $W$ equals
$$
 z\sum_{\substack{e\in E\text{ of the coarse lattice}\\\mathrm{links}}}
 \langle V_e-W_e,Q_e\rangle .
$$
The Haar normalizers cancel. The absolute value is at most $d$. The actual conditional law sums these product densities with the same nonnegative shared-tag probabilities at $V$ and $W$. Thus the ratio of the two actual densities belongs to $[e^{-d},e^d]$ for every input. The densities are strictly positive since the tags sum to one. The [marked law](OctoberMarkedTagLaw.lean) supplies the shared-tag distribution. The [Lean comparison](OctoberOutputComparison.lean) also applies to the original abstract gauge groups with supplied one-link price differences.

Take any nonzero finite positive incoming measure. It can be the positive three-mass Ward envelope after any previous October steps. Let $H$ be a real incoming mark with $|H|\le1$, and write $h(V)$ for its conditional mean at $V$. Bayes' formula here is the integral of $H$ times the original kernel density against the incoming measure divided by the same integral with mark one. Apply the density bound separately to the nonnegative marks $1+H$ and $1-H$. If both have positive integral, this gives
$$
 e^{-2d}\frac{1+h(W)}{1-h(W)}
 \le \frac{1+h(V)}{1-h(V)}
 \le e^{2d}\frac{1+h(W)}{1-h(W)}.
 \tag{2}
$$
If either integral vanishes then $H$ is almost surely the corresponding constant and $h(V)=h(W)$. Equation (2) gives
$$
 |\operatorname{arctanh}h(V)-\operatorname{arctanh}h(W)|\le d,\qquad
 |h(V)-h(W)|\le 2\tanh(d/2).
$$
The last bound follows by maximizing $\tanh(x+d)-\tanh x$ over the real $x$, at $x=-d/2$. These constants are attained in the comparison family of freely chosen tagged predictions. Use two predictions with each changed link parallel or antiparallel to the corresponding chord, assign marks $+1,-1$, and choose the positive prior odds to give $h(W)=-\tanh(d/2)$. The mixture then gives $h(V)=\tanh(d/2)$, interchanging the two predictions if $z<0$. No attainment assumption on October frame predictions enters (2).

For two independent fine fields the final kernel is a product. Add (1) for the two fields. For the [bounded Ward marks](../wilson/ward_ensemble/bounded_ward.md), the difference of the two products of elementary marks forming a numerator or denominator lies in $[-2,2]$. Use half that difference for $H$. At a specified outgoing pair $W$, a strict positive sign persists throughout
$$
 |z|\sum_{\substack{e\text{ in the two outgoing fields}\\\mathrm{links}}}
 \|V_e-W_e\| < \operatorname{arctanh} h(W);
$$
for a negative sign use $-h(W)$ on the right. The radius depends only on the measured conditional margin and the changed outgoing links. A verified conditional margin at one or more masses and adequate weight of the covered fields are still needed to determine the sign of the integrated Ward numerator.

## A single measured plaquette class certifies an integrated sign

Observe only the absolute scalar part of the final plaquette holonomy on each of the two independently blocked fields. All unobserved links and the holonomy axes are integrated. The positive reference is probability Haar projected onto this observable. Conditional means at specified scalar parts below denote the continuous density quotients. If a signed fine mark is $H$, the sign of interest is that of its integral in the incoming positive measure. Write $K$ for the outgoing likelihood at the observed class, including the shared tags. If $0<a\le K\le b$, the posterior integral of the positive part of $H$ is at most $b$ times its prior integral, up to the common posterior normalizer. The posterior integral of its negative part is at least $a$ times its prior integral, with the same normalizer. Hence
$$
 \mathbb E[H\mid W]>\frac{b-a}{b+a}\mathbb E[|H|\mid W]
 \quad\Longrightarrow\quad \mathbb E H>0 .
 \tag{3}
$$
Apply this to $-H$ for the other sign. Equality at the threshold gives at most a nonstrict conclusion. If the conditional absolute integral vanishes, positivity of the likelihood forces $H=0$ almost surely. For independent outgoing fields, their positive likelihood bounds multiply. This holds for the two-replica undivided numerator and fitting determinant, each divided by its original sampling envelope. The conditional mean of the absolute mark in (3) uses the same conditional measure as the signed mean.

For a loop of $l$ distinct edges, the October character multiplier in irreducible dimension $k$ is $(I_k(z)/I_1(z))^l$, where $I_k$ is the modified Bessel function of the first kind and $z>0$. Given the tagged predicted holonomy $Q$, the outgoing class at angle $\theta$ has density relative to the Haar class law $(2/\pi)\sin^2\theta\,d\theta$ given by
$$
 1+\sum_{\substack{k\ge2\\\mathrm{irreps}}}
   \left(\frac{I_k(z)}{I_1(z)}\right)^l
   \frac{\sin(k\theta)}{\sin\theta}\,\chi_k(Q).
 \tag{4}
$$
Here $\chi_k$ is the trace in the dimension-$k$ representation. Indeed the Haar conjugation average of its representation matrix at angle $\theta$ is the scalar $\sin(k\theta)/(k\sin\theta)$ times the identity. This cancels the factor $k$ in the central convolution density. The same calculation works if the incoming marked measure breaks conjugation symmetry. [October loop multipliers](../wilson/averaged_gap/terminal_cycle_sources.md)

For $n$ quadrature nodes, use angles $j\pi/(n+1)$ and weights $2\sin^2(j\pi/(n+1))/(n+1)$ for $1\le j\le n$. Their weighted character average equals
$$
 \frac{2}{n+1}\sum_{\substack{1\le j\le n\\\mathrm{angle\ nodes}}}
 \sin\frac{j\pi}{n+1}\sin\frac{kj\pi}{n+1}
 =
 \mathbf1_{k\equiv 1\bmod 2(n+1)}-\mathbf1_{k\equiv-1\bmod 2(n+1)} .
$$
This follows by sine orthogonality on $1,\ldots,n$ and the $2(n+1)$ periodicity in $k$. Since $|\chi_k(Q)|\le k$, the weighted class likelihood differs from one by at most
$$
 \sum_{\substack{k\ge2,\ k\equiv\pm1\bmod 2(n+1)\\\mathrm{irreps}}}
 k\left(\frac{I_k(z)}{I_1(z)}\right)^l .
 \tag{5}
$$
This bound, denoted by $u$, is uniform in $Q$ and therefore survives the original shared-tag mixture and every incoming measure. Pair the nodes with scalar parts of opposite sign to observe the folded, adjoint class. For $n=2$ there is precisely one observed value, $|\operatorname{Re}V|=1/2$. The dimension-three character vanishes there. For $u<1$ the two independent class likelihoods have product between $(1-u)^2$ and $(1+u)^2$. In (3) their threshold is $2u/(1+u^2)$.

For $z=183/50$, $l=4$, the following strict upper bounds use the positive Bessel series, $I_{k+1}(z)/I_k(z)\le z/(2k+2)$ and an outward rational bound for the entire omitted tail.

| Signed angle nodes $n$ | Distinct absolute scalar parts per field | Upper bound for the two-field threshold |
|---:|---:|---:|
| 2 | 1 | $2781/10^8$ |
| 3 | 2 | $9415/10^{13}$ |
| 4 | 2 | $4124/10^{18}$ |

For several class values average the **unnormalized** signed class densities with the quadrature weights, and do the same for their absolute-mark densities. A stronger sufficient test verifies the same signed margin at every node pair. The common threshold applies to their positive weighted sum. For a single value the unknown posterior normalizer cancels exactly. The terminal observations are auxiliary to the original Ward insertions. The cluster measurements of the unconditioned bare fields do not measure these conditional signs. [Exact rational threshold calculation](check_ward_class_quadrature.py)

## Relative accuracy on the selected October scale sequence

Fix the physical period and a terminal scale with a plaquette on four distinct bonds. Let $N$ now be the finest side, $V=N^4$ and $\beta$ its original Wilson stiffness. At the fixed last step the noise stiffness is bounded uniformly in the finest cutoff. Indeed the selected calendar's band bounds the incoming coupling of that step between half and twice its fixed reference coupling, and the last penalty is fixed. Let $Y$ denote the original undivided mixing projection on one field or either physical Ward determinant on two independent fields. Choose at most $\beta^q$ predetermined interior physical times for fixed $q\ge0$, bounded $b_N$, and fixed $p\ge1$, independently of the displacement $x$ in $m=-b_N/\beta+x/\beta^p$, as in the [signed integral bound](../wilson/averaged_gap/funded_ward_rooted_pressure.md). For almost every fixed real displacement $x$, for every sufficiently large mesh,
$$
 \mathbb E|Y|\le \exp\!\left(CV\beta^{-2/3}(1+\log\beta)^6\right)|\mathbb E Y|
 \tag{6}
$$
simultaneously for those observables. The expectation integrates the original pure probability on the finest field or field pair. Additional positive October transitions have total mass one.

Take $n=\lceil V\beta^{-3/2}\rceil$ in the class quadrature. The first nonconstant surviving dimension is $2n+1$. For $z>0$, multiplying $I_{k+1}(z)/I_k(z)\le z/(2k+2)$ gives
$$
 I_k(z)/I_1(z)\le (z/2)^{k-1}/k!.
$$
At $z=0$ all nonconstant multipliers vanish. For uniformly bounded $z$ and sufficiently large $k$, the factorial bound gives $I_k(z)/I_1(z)\le\exp[-(k\log k)/2]$. Summing the positive tail in (5) for $l=4$ yields $u\le\exp[-n\log n]$ for sufficiently large $n$. Under one or two independent last transitions the quadrature replaces the integrated likelihood one by a factor differing from one by at most $2u+u^2$, uniformly in the incoming histories and original shared tags. Let $\mathbb E_{\rm quad}Y$ denote the quadrature of the unnormalized outgoing class density of $Y$. Then
$$
 \frac{|\mathbb E_{\rm quad}Y-\mathbb E Y|}{|\mathbb E Y|}
 \le (2u+u^2)\exp\!\left(CV\beta^{-2/3}(1+\log\beta)^6\right)
 \le \exp[-(n\log n)/2] .
 \tag{7}
$$
For the final inequality the selected fine coupling obeys $\beta/\log N\to 11/(3\pi^2)$. Consequently $\log n/\beta\to12\pi^2/11$ and $n\log n/[V\beta^{-2/3}(1+\log\beta)^6]\to\infty$. The number of class nodes per field satisfies $n/V\to0$. Each two-field determinant is a sum of products of single-field integrals. Its quadrature therefore uses products of single-field quadrature sums. This preserves the signs of the mixing projection, numerator and fitting determinant, including the full physical probe, at the displacements covered by (6). Evaluating those signed fine-field integrals at the class nodes on the interacting trajectory remains open. [Selected coupling](selected_history_comparison.md) · [Independent review](terminal_ward_sign_review.md)

For all interior times together, let $r=\beta^{-1/3}(1+\log\beta)^2$ and $\delta=\beta^{-2/3}(1+\log\beta)^5$ as in the signed-integral proof. Its sublevel estimate for $N$ times deletes length at most $C\beta^p N r e^{-u}$ from each bounded interval of displacements. Taking $u=\log N+(p+4)\log(2+\beta)$ gives length at most $Cr\beta^{-4}$, summable along the selected geometrically refining side sequence because $\beta$ grows at least linearly with depth. Outside the deleted set the three signed-to-absolute costs in logarithmic units are at most $CV\delta(1+u)+CV/\beta$, hence at most $CV\beta^{1/3}(1+\log\beta)^5$. This follows from the same positive-reference upper estimate for each physical insertion and its lower on the complementary mass set. For $n=\lceil V\beta^{-1/2}\rceil$ the ratio of $n\log n$ to this last bound grows without bound, since $\beta^{1/6}/(1+\log\beta)^5$ does. Thus (7), with this choice of $n$, holds at every interior lattice time simultaneously for almost every fixed displacement. The terminal scale and period remain fixed.
