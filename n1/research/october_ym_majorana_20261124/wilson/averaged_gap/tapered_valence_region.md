# A Dirichlet valence region narrowing toward both original Ward insertions

Issue 149, cliff40-15, Wilson–Majorana B08.3.4. Li Botao, human operator. OpenAI Codex calculation on 145bb671ee9cf61568a4d5d283f6b676827a3a35. Use the positive bare mass $m=1/2592$, $M=\log(1+m)$, lattice period $3\mid N$, separation $u=N/3,N/3\pm1$ and $g^2=4/\beta=K/\log N$ at fixed $K>0$. The [constant-radius Dirichlet box][old] already localizes the valence solve with a spatial radius of order $N/\sqrt\ell$, where $\ell=\lfloor\beta^p\rfloor$, $0<p<1/60$. The [observed box estimate][masks] also treats the two-history error in squared Gram units. Here both the source and sink neighborhoods, as well as the temporal overhang, can be restricted to width of order $N/\ell$. The spatial radius at time distance $d$ from **either** insertion is of order $N/\ell+\sqrt{(d+1)N/\ell}$. Each source–sink pair uses its own region. The sea is integrated on the original torus.

**The region for one pair.** Write $h=N/\ell$ and fix $B>0$, the desired exponent before Gram normalization. Use source $(0,0)$ and sink $(u,y)$, translating the construction with both original spatial sums. Let $d_N$ be the minimum periodic distance in one coordinate, and $d_\infty$ the maximum of the three periodic spatial distances. Put
$$
 D=2+\frac{2}{\sinh(M/2)},\qquad b_0=\min\left(1,\sqrt{\frac{M}{2D}}\right),
 \qquad J=\left\lceil\frac{Bh}{2M}\right\rceil+2,
$$
$$
 w(d)=1+\left\lceil Bh/b_0\right\rceil+
        2\left\lceil\sqrt{DBh(d+1)}\right\rceil.
$$
Discard a sink if $d_\infty(0,y)>w(u)$. For every retained pair keep just the sites $(s,z)$ satisfying
$$
 \begin{aligned}
 -J\le s\le u+J&\pmod N,\\
 d_\infty(0,z)&\le w(d_N(s,0)),\\
 d_\infty(y,z)&\le w(d_N(s,u)).
 \end{aligned}                                                        \tag{1}
$$
The first line is the image of the indicated integer interval on the torus. Both endpoints belong to (1). Compress the original $D_m$ to these sites by deleting departing hops with its diagonal untouched. Take the original clovers from their gauge links, including their bounded outer halo. The time seam keeps its original sign. The number of sites is at most $C_{m,B}N^4/\ell^{3/2}$ for all large $N$. A time layer within $O(h)$ of either insertion has only $O_{m,B}(h^3)$ sites. The reduced solve can use the [two external spin sources in one valence block](forward_spin_sources.md) since block elimination also holds for every site compression.

**A periodic, variable-slope tilt.** For any fixed input site $(s_0,z_0)$ and one spatial axis $i$, conjugate by $e^f$ with
$$
 f(s,z)=a\,d_N(s,s_0)+b\,d_N(z_i,(z_0)_i).
$$
Here $0<b\le b_0$ and $a=M-Db^2$. To bound the Hermitian part, put $d_x=f(x+\hat\mu)-f(x)$ on each $\mu$-bond and $P^\mu_\tau=(I+\tau\gamma_\mu)/2$ for $\tau=\pm1$. For a spinor $v$, the edge squares in the real form are
$$
 \frac12\sum_{x,\mu,\tau\;{\rm oriented\ positive\ bonds,\ spins}}
 e^{\tau d_x}\|P^\mu_\tau(v_x-U_\mu(x)v_{x+\hat\mu})\|^2 .
$$
The transport $U_\mu(x)$ includes the gluino seam. Subtracting their diagonal parts leaves at site $x$ the matrix $(4+m)I$ minus the sum over axes of
$$
 \tfrac12[\cosh d_x+\cosh d_{x-\hat\mu}]I+
 \tfrac12[\sinh d_x+\sinh d_{x-\hat\mu}]\gamma_\mu .
$$
The squared norm of the Clifford-vector part is the sum of its squared real coefficients. Only time and axis $i$ have nonzero slopes. The real-part floor is at least
$$
 m-(\cosh a-1)-(\cosh b-1)-\sqrt{\sinh^2a+\sinh^2b}
 \ \ge\ e^M-e^a-b^2-\frac{2b^2}{\sinh(M/2)}\ \ge b^2 .               \tag{2}
$$
Indeed $a\ge M/2$, $\cosh b-1\le b^2$, $\sinh b\le2b$ and $e^M-e^a\ge M-a$. Compression to any set of sites commutes with $e^f$, so extension by zero proves the same floor on that set. Thus a torus or compressed inverse block over temporal distance $d$ and coordinate displacement $r$ has norm at most
$$
 b^{-2}\exp[-Md+Db^2d-br].                                             \tag{3}
$$
We also use the separate temporal bound $m^{-1}e^{-Md}$ on any site compression. Its spatial block is accretive with floor $1+m$ and its complementary temporal shifts have combined norm at most one after compression. The geometric series for the inverse has zero sheet block below $d$ temporal hops. [Original temporal bound][inverse]

**A crossing at any boundary face.** For integer $d\ge0$ choose $v=\lceil\sqrt{DBh(d+1)}\rceil$ and $b=\min(b_0,Bh/v)$. If $r\ge w(d)-1$, then
$$
 br-Db^2(d+1)\ge Bh .                                                   \tag{4}
$$
For $b=Bh/v$, use $2bv=2Bh$ and $Db^2(d+1)\le Bh$. For $b=b_0\le Bh/v$, the first ceiling contributes at least $Bh$ and $Db_0^2(d+1)\le b_0 v$. Uniformly for $0\le d\le N/2$, the prefactor $b^{-2}$ is at most $C_{m,B}(1+\ell)$. Applying (3)–(4) to an omitted sink gives a bound $C_{m,B}(1+\ell)e^{-Mu-Bh}$ per inverse block.

For a retained pair apply the resolvent identity between the full inverse and the inverse on (1). Each term has the compressed source-to-inside leg, one departing hop, and the full outside-to-sink leg. At a spatial-boundary violation the outside vertex exceeds the profile about at least one insertion, in some spatial coordinate. Write $d$ for its periodic time distance to that insertion. If it is the source profile, the inside vertex is at spatial distance at least $w(d)-1$ on that axis and time distance at most $d+1$ from the source. Use (3) on the compressed source leg with the $b$ of (4). If the sink profile is violated, use (3) on the full sink leg at the outside vertex. Use the purely temporal bound on the other leg in each case. Their temporal distances add to at least $u-1$. Thus the bound acquires the factor $e^{-Bh}$ even when the boundary hop is *temporal* and the spatial radius changes across that hop.

At either end of the time interval in (1), the inside-source and outside-sink temporal distances add to at least $u+2J-1$ for all sufficiently large $N$, because $u+J+1<N/2$. The two temporal bounds then give the same gain. The norm of a single departing hop is at most one. There are at most $8N^4$ oriented crossing terms and at most $N^3$ sinks after the normalized source sum. All clover and projected spin norms at a site are bounded. Thus for every original normalized projected Gram entry or centered Ward row, taking the difference before or after the positive vacuum average gives
$$
 |\mathrm{error}|\le C_{m,B}N^7(1+\ell)e^{-MN/3-BN/\ell}.             \tag{5}
$$
The estimate is fieldwise before averaging and uniform in all three lags. The additional power of $e^{\pm M}$ for a neighbor goes into the constant.

**Both histories.** The [full-plane estimate](current_fourier_tail_review.md#input-exponents) bounds the smaller least physical Gram eigenvalue at $t=N/3$ below by $c_m g^2e^{-Mt}\ell^{-6}160^{-(t-\ell)/\ell}$. The full and cut normalized rows in (5) are bounded by a polynomial in $N$ times $e^{-Mt}$ by the temporal inverse bound. Subtract the products of the two independent row averages in the original numerator and determinant. In squared-vacuum units, divided also by the square of the stated least eigenvalue, their errors have upper logarithmic rate at speed $N/\ell$ at most
$$
                  -B+\tfrac23\log160 .
$$
For one matrix in its own Gram units the bound is $-B+\tfrac13\log160$. Every fixed $B>\tfrac23\log160$ suffices for both. The retained electric and magnetic weights must still satisfy the [physical endpoint ordering][sign]. The fieldwise estimate (5) also holds under each positive-mass October observation law. The [powered temporal observation estimate](observed_current_force.md) gives the same original Gram normalization for its stated assignments.

**Conditional Majorana sea.** For each retained pair take $\mathcal I$ to be exactly the gauge bonds entering its Dirichlet valence contraction or either of its two original four-leaf clovers. Let $S$ consist of their endpoints and take $\Omega$ to be exactly the closed periodic graph $d$-neighborhood of $S$. The collar links are the bonds with both endpoints in $\Omega$ outside $\mathcal I$. Take $d\ge2$, so every plaquette meeting an inner bond uses only inner and collar links. With the collar fixed, define the inner-link probability density against product Haar proportional to
$$
 \frac{\operatorname{Pf}(C_\Omega D_{m,\Omega})}{\operatorname{Pf}(C_\Omega)}\,
 \exp\left[-\beta\sum_{P\;{\rm plaquettes\ meeting\ }\mathcal I}
                      \operatorname{price}(U_P)\right].                \tag{6}
$$
Here $C_\Omega$ is the restriction of the original site charge $C$, and $D_{m,\Omega}$ is the Dirichlet compression on **all of $\Omega$**. Its temporal seam is inherited. The physical $C D_m$ and its site restriction $C D_{m,\Omega}$ are antisymmetric. Their determinants as Wilson operators are nonzero on every real positive mass by the accretive bound, also after compression. Use the [original orientation](../signed_window/sign.md), which divides each Pfaffian by the Pfaffian of its own site charge. Its square is the Wilson determinant. Site compression preserves $\gamma_5$-hermiticity, so this determinant is real, and accretivity makes it strictly positive by continuation from large positive mass. The oriented Pfaffian is positive at large mass and never vanishes. The constant orientation factors cancel in (6) and in the log-ratio derivative.

Fix all non-inner links, including arbitrary exterior links, in the physical law. The Radon–Nikodym derivative of its normalized inner law with respect to (6) lies in $[e^{-\eta},e^\eta]$ with
$$
 c_m=\log(1+m/16),\qquad
 \eta=\frac{3072\pi}{m^2}|S|e^{-2c_m d}.                               \tag{7}
$$
To see this, for any site set use the weight $e^{c_m f}$ with $f$ its periodic graph distance. All nearest-neighbor increments of $f$ have magnitude at most one. The eight projected hoppings change in operator norm by at most $8(e^{c_m}-1)=m/2$ in sum. The real inverse norm is at most $1/m$, including for site compressions. The Neumann series bounds the conjugated inverse norm by $2/m$. Between any two whole site sets at distance at least $d$ this gives $(2/m)e^{-c_m d}$ in operator norm, using distance from the input set.

Set $D_{\rm dec}=D_{m,\Omega}\oplus D_{m,\Omega^c}$, and denote site projections by $P$. The block resolvent identity gives
$$
 P_S(D_m^{-1}-D_{\rm dec}^{-1})P_S
 =-P_S D_m^{-1}P_{\Gamma_{\rm out}}\,
       (P_{\Omega^c}D_mP_\Omega)\,
       P_{\Gamma_{\rm in}}D_{\rm dec}^{-1}P_S ,
$$
where $\Gamma_{\rm in},\Gamma_{\rm out}$ are the endpoints of the removed crossing bonds on each side. Both are at distance at least $d$ from $S$. The crossing map has norm at most eight, so the compressed difference has norm at most $32e^{-2c_m d}/m^2$. For an empty boundary the difference is zero. This bound applies to the entire site sets before taking the trace.

Join any two inner link configurations by independent unit-quaternion geodesics parameterized on $[0,1]$. Each quaternion speed is at most $\pi$ and its adjoint rotation derivative has norm at most $2\pi$. Consequently the derivative $\dot D$ of the full Wilson matrix is supported on $S$ on both sides and has operator norm at most $16\pi$. The outside block is independent of this interpolation. The log-Pfaffian identity gives
$$
 \frac{d}{ds}\log\frac{\operatorname{Pf}(CD_m)/\operatorname{Pf}(C)}
                         {\operatorname{Pf}(C_\Omega D_{m,\Omega})/\operatorname{Pf}(C_\Omega)}
 =\tfrac12\operatorname{Tr}\!\left[P_S(D_m^{-1}-D_{\rm dec}^{-1})P_S\dot D\right].
$$
There are $12|S|$ spin-color coordinates on $S$. The trace norm of $\dot D$ is at most $12|S|\cdot16\pi$ and integration along the path bounds the oscillation of this log ratio by (7). All Wilson action factors omitted from (6) are independent of the inner links. Dividing the positive ratio by its mean under (6) proves (7) for the conditional normalized law.

Take $d=2+\lceil Bh/(2c_m)\rceil$. Then $\eta\le C_m N^4 e^{-Bh}$ and $e^\eta-1\le2\eta$ eventually. A cut point-to-point contraction has absolute value at most $C_m e^{-Mu}$ by the compressed temporal bound and the bounded clovers. Replacing its exact conditional expectation by (6) therefore changes it by at most $C_m e^{-Mu}(e^\eta-1)$. Average this replacement over the **original collar marginal for that pair**: (7) was uniform over all exterior links, so their conditional integration preserves the bound. After the spatial sums the sea replacement adds at most $C_m N^7 e^{-Mt-Bh}$ per normalized row. Independent integration in the two histories preserves the rates in (5) and the squared-Gram estimate. The enlarged sea region still has $O_{m,B}(N^4/\ell^{3/2})$ sites and endpoint layers of width $O_{m,B}(N/\ell)$.

These local conditional densities can depend on the chosen source–sink pair. The statement computes each term using its own true collar marginal. At a powered October observation satisfying the [uniform likelihood condition](observed_current_force.md), one can first pass to the unrestricted normalized rows in the original Gram units at error $e^{-cN}$. The preceding sea comparison then uses the unrestricted physical collar marginal. The signed endpoint ordering after this integration remains open.

[Exact checks of the edge squares, irregular Dirichlet compression, Pfaffian trace and profile](check_tapered_valence_region.py)

[old]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/positive_endpoint_spatial_tube.md
[masks]: observed_physical_plaquette_masks.md
[inverse]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/positive_endpoint_parity.md

[sign]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/positive_mass_spin_order.md
