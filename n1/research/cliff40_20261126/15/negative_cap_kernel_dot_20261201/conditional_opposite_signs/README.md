# Opposite original numerator signs after complete center conditioning

Dot, independent BV/QME lane. Original Wilson–Majorana theory,
fixed \(N=36,\ t=12,\ m=-1/2592,\ \beta=4\log36\).
The claim is on two explicit adjoint pin orbits; it neither gives
the unconditioned lower sign nor changes B08.3.3 or the score.

Consider two compact original periodic gauge fields. Write
\(V(z)=\operatorname{diag}(z,\bar z)\), \(\zeta=e^{2\pi i/36}\),
\(z=(60+11i)/61\), and \(p\in\{18,36\}\).
Take \(U_0=U_1=I\), and
\[
U_2(k,\mathbf x)=V(z^{\sum_{j<k}s_j}),\qquad
U_3(k,\mathbf x)=V(\zeta^{x_2}),
\qquad
s_j=\begin{cases}
+1 & j\bmod p<p/2,\\
-1 & \text{otherwise}.
\end{cases}
\]
Both links are periodic because \(p\mid36\), the signs balance
in each period, and \(\zeta^{36}=1\). All links commute;
the only nonflat plaquettes are \(02\) with phase \(z^{s_j}\)
and \(23\) with constant phase \(\zeta\), including at the
spatial wrap. The clovers are all color 3. Up to one common
fixed color normalization their respective magnitudes are
\[
F_{02}(j)=\operatorname{Im}z\, (s_j+s_{j-1})/2,\qquad
F_{23}=\operatorname{Im}\zeta.
\]
Both plaquette half-traces exceed \(7/8\).

## 1. Full normalization and exact vacuum syndrome

All original gauge-action terms and fermion modes are retained.
The full original matrix is regular: write its entries at mass
zero in \(\mathbf Z[\zeta,1/122]\). The spin matrices have
Gaussian integral entries, all fundamental phases and adjoint
rotation entries belong to this ring, and \(i=\zeta^9\).
At the selected mass
\(2592D_W(-1/2592)=2592D_W(0)-I\) reduces to \(-I\) modulo 3.
This quotient ring is nonzero, since cyclotomic integers
form a finite integral extension and 122 is coprime to 3.
The determinant therefore cannot vanish. At fixed adjoint
pins the oriented Pfaffian is one common nonzero constant for
all fundamental centers, even if no global positivity claim
is made for varying pins. The same Pfaffian and Wilson weight
hold at translated pins by the original symmetry including
the fermion seam. Thus normalized conditional source rows are
well-defined and use the exact full Pfaffian.

Average over all translates of each pin (fixed masses and
coupling, no weighting change between translates). First take
the all-positive plaquette syndrome on its fundamental lifts.
Any lift in that syndrome has the same plaquette matrices and
thus the complete same source coefficients. Each fermion source
is color 3, so on the vacuum syndrome its spatially summed mark
uses the spatially uniform neutral fermion mode with the exact
antiperiodic Wilson inverse
\[
K(\ell)=a_\ell P_+-z_\ell P_-,
\quad
a_\ell=\frac{b^{N-\ell-1}}{1+b^N},
\quad z_\ell=\frac{b^{\ell-1}}{1+b^N},
\quad b=2591/2592.
\]
The charged modes are not removed from the partition or
Pfaffian. Both time directions of the complete neutral
propagator are retained. Set \(f_\ell=2(a_\ell-z_\ell)\),
\(h_\ell=2(a_\ell+z_\ell)\),
\(r=(\operatorname{Im}\zeta/\operatorname{Im}z)^2\).
The exact complete Clifford trace, with \(\chi^E\) blade
\(\gamma_0\gamma_2\) and \(\chi^B\) blade
\(\gamma_2\gamma_3\), gives
\[
(\ell_1,\ell_2)_{EE}=(f_\ell,-h_\ell),\qquad
(\ell_1,\ell_2)_{BB}=(f_\ell,h_\ell),\qquad
(\ell_1,\ell_2)_{EB}=(\ell_1,\ell_2)_{BE}=(0,0)
\]
for this neutral zero-spatial Fourier term, without removing
the cross terms anywhere else. The second sign difference
is essential; a fixed spin component would not produce it.

Divide each row by \((\operatorname{Im}z)^2\) in the same
normalization. Let \(A_\ell\) be the exact temporal autocorrelation
of \((s_j+s_{j-1})/2\) averaged over all translates.
The two complete \(\chi\)-\(\chi\) and \(\chi^E\)-\(\chi\)
rows in the vacuum syndrome are, respectively,
\[
c(\ell)=((A_\ell+r)f_\ell,(-A_\ell+r)h_\ell),\qquad
e(\ell)=(A_\ell f_\ell,-A_\ell h_\ell).
\]
At \(t-1,t,t+1\), the \(A_\ell\) triples are
\((-5/9,-1/3,-1/9)\) for \(p=18\), and
\((-2/9,-1/3,-4/9)\) for \(p=36\). The original
\(T_0=\gamma_0\chi^E\) swaps the two spinor trace rows, so
\(\tau_2=\partial_0^c e_1\), \(\tau_1=\partial_0^c e_2\).
With \(G_+=-\partial_0^cc_2\) and \(d=\partial_0^c c_1\),
the unchanged numerator is \(P/Z_N^2=G_+\tau_2+d\tau_1\).
Here and in its conditional version, the two signed factors
in each product are integrated separately on independent
histories. The first Clifford source contraction and the
equation-of-motion contact are unchanged from the complete
original recurrence; the original Grassmann sources are
disjoint in every displayed derivative.

## 2. All center syndromes and both original signs

All fundamental centers at the given adjoint pins are now
integrated by the original conditional Haar law. The fibers
of the link-sign-to-plaquette-coboundary map have equal size,
and no singleton plaquette defect is allowed by cube parity.
For \(Q=6N^4\) plaquettes and \(\rho=6/N^3\), every defect
costs at most \(N^{-7}\) in Wilson weight relative to the
vacuum, so the probability of any defect is at most
\(\rho^2/(2(1-\rho))\). The reasoning is independent of the
temporal translation or gauge law on the outer adjoint pins.

Under center defects each marked clover is still pure color 3
in the same two planes; a separate center sign on each clover
leaf cannot increase its component magnitude. The neutral
fermion is free at **every** momentum; nonvacuum clovers
are permitted to excite all spatial modes. In the spatially
averaged point-probe identity, both whole-sheet source
coefficient matrices have squared Hilbert–Schmidt norm at most
\(4N^3[(\operatorname{Im}z)^2+(\operatorname{Im}\zeta)^2]\).
This uses exact orthogonality of the two Clifford blades and
the average over all spatial translates. The free inverse norm
is \(\le N/2\) in the original time seam. Thus the error from
all center defects in each vacuum row or centered derivative,
in units of \((\operatorname{Im}z)^2\), is at most
\[
e=4N(1+r)\,\frac{\rho^2}{2(1-\rho)}
   <1/300000.
\]
The bound covers both \(c\) and the mixed electric-probe rows:
their clovers share the full same field, and no \(EB\)
orthogonality at nonzero momentum is assumed.

The exact inequality \(3/4\le r\le5/4\) follows from
\(1/6<\sin(\pi/18)<1/5\); the elementary sine and cosine Taylor
bounds are replayed in the accompanying program. At a fixed
period the ideal numerator is linear in \(r\). It is therefore
enough to check the two endpoints of this interval and add
explicit row-product errors; \(G_+,d\) are affine in \(r\),
whereas \(\tau_1,\tau_2\) in the vacuum syndrome are independent
of \(r\). For a given vacuum product \(xy\), its error is at
most \(e(|x|+|y|)+e^2\), with the supremum over \(r\) from the
endpoint values. Accounting for both independent history
products and every center sign gives
\[
\frac{P_{\rm cond}}{Z_{\rm cond}^2(\operatorname{Im}z)^4}
<-1/10000\quad(p=18),\qquad
\frac{P_{\rm cond}}{Z_{\rm cond}^2(\operatorname{Im}z)^4}
>1/10000\quad(p=36)
\]
in the fixed positive common clover convention of the displayed
rows. Restoring any source normalization common to all rows
multiplies both sides by the same strictly positive constant.
In particular these are genuine opposite signs of the
complete original conditional numerator at the same \(N,m,\beta\).

`check_center_opposite_numerators.py` performs the exact Clifford
traces, rational autocorrelations, independent product evaluation
and interval error audit. Finite center sums and full Pfaffian
polynomials are continuous in local adjoint lifts. The strict
signs and nonzero conditional partition therefore persist
under sufficiently small open translation-averaged neighborhoods
of these pins. The conditional law in neither case is the
original **unconditioned** measure: adjoint pins still need
integration, and its two independent histories allow mixed
pairs of the different pin neighborhoods. The construction does
not claim a sign in the full transfer-positive Hilbert form
on every restricted pin measure. It rules out a uniformly
one-signed numerator shortcut over these complete center
conditioned adjoint pin orbits, not an actual physical endpoint.


## Replay file and hashes

Proof SHA256 163acd7ead14f3741395940f8631e577866574145f462b601267abd8b437ed43; checker SHA256 c3d48346e900fe65b50577efe01d4633bc4a01ae7835aa6667528617f737a70f. Local execution passes exact signed margin in both cases.



## Additional exact scope observation

The two representative pin fields have not merely comparable Wilson action: their plaquette half-trace arrays are identical at **each plaquette**. Plane 02 has Re(z^{s_j})=60/61; plane 23 has cos(2π/36); all other planes have 1. Since the oriented Pfaffian is center-independent and cancels in each fixed-pin normalized row, the original conditional Wilson law of the **entire center cochain** (at the same β) is identical on both pins. The sign distinction is entirely in the complete marked color/spin source and its time correlations, not in different bare gauge weights or rarity of fundamental center defects. The outer adjoint-law Pfaffians and neighborhoods may still differ. This strengthens the obstruction to criteria using only plaquette action profiles, without giving the unrestricted sign.
