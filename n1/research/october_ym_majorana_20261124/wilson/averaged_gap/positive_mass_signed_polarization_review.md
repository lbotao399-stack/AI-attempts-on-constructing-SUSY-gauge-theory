# Signed temporal polarization of the massive Wilson current

Issue 149, Wilson–Majorana B08.3.4, base `b591a887ac5741c673c4fed0bc8a63ef9850f7c1`. Li Botao, human operator. OpenAI Codex, independent calculation. At $m=1/2592$ put $M=\log(1+m)$ and use $g^2=4/\beta=K/\log N$ with fixed $K>0$. This checks the proposed two-window argument and derives a uniform sum bound for either of the actual diagonal physical Grams $G_{+,EE}$ and $G_{-,BB}$.

**Signed clover contraction.** For $X=E,B$ and an orthonormal external spin state $\alpha$ of temporal eigenvalue $\sigma=\pm1$, take the site column $\chi^X\alpha$ at every spatial site on slice $r$ and divide the concatenated column by $N^{3/2}$. Denote the resulting slice vector by $\xi_{r,\alpha}$. The full spatial sum at the sink and the original spatial average at the source give exactly this symmetric normalization. The six real-color blade matrices are anti-Hermitian. The [original worker][worker] first uses the source column and then contracts the sink row with the explicit scalar $-\sigma$. Thus for separated non-wrapping positive lag $u$,
$$
 G_{\sigma,XX}(u)=\sigma\,\mathrm{Re}
  \sum_{\alpha\ {\rm external\ spin\ states\ of\ sign}\ \sigma}
  \mathbb E_\mu\langle\xi_{r+u,\alpha},D_m^{-1}\xi_{r,\alpha}\rangle .
 \tag{1}
$$
The expectation is in the original oriented positive physical vacuum. On the indicated diagonal this is nonnegative after integration by the reflected transfer Gram. The fixed minus sign of the negative-spin readout is essential in (1). An electric blade interchanges the two temporal spins, and a magnetic blade preserves them. Precisely the two cases $(\sigma,X)=(+,E),(-,B)$ put *both* vectors in the range of the valence projector $P_-=(I-\gamma_0)/2$. The two-source temporal extent of an electric plaquette is retained in its coefficient, whereas its gluino index is at time $r$. The physical one-face estimates imply $\sum_\alpha\mathbb E_\mu\|\xi_{r,\alpha}\|^2\le C_m g^2$, uniformly in $r$. [Original two-spin reduction][spin] · [Vacuum face estimate](positive_mass_plaquette_masks.md)

**Weighted inverse.** Let $f$ be real and periodic on the time lattice with increments $d_r=f(r+1)-f(r)$ of modulus at most one. It may be chosen to increase by one for $\lfloor N/2\rfloor$ consecutive edges and decrease back to its initial value on the complement. Write $L_f=e^{Mf}D_m e^{-Mf}$. The positive-spin temporal hop reads time $r-1$ and the negative-spin hop reads $r+1$. In its Hermitian quadratic form each edge $r\to r+1$ therefore has weight $w_{r,\tau}=e^{\tau M d_r}$ in temporal spin $\tau=\pm1$. For a spinor $v$ and the original unitary temporal transport $T_r$ carrying the neighbor back to $r$, its real form is
$$
 \begin{aligned}
 \mathrm{Re}\langle v,L_f v\rangle
 &=\langle v,W_s v\rangle
   +\frac12\sum_{r,\tau\ {\rm time\ edges,\ spins}}
      w_{r,\tau}\|P_\tau(v_r-T_rv_{r+1})\|^2\\
 &\quad+\sum_{r,\tau\ {\rm time\ sites,\ spins}}
       \left[e^M-\frac{w_{r-1,\tau}+w_{r,\tau}}2\right]\|P_\tau v_r\|^2 .
 \end{aligned}
$$
Here $W_s$ is the original nonnegative spatial half-Laplacian. The off-diagonal spatial Clifford terms have zero real form. The antiperiodic sign stays in the unitary $T_{N-1}$; periodicity of $f$ preserves that sign. Every bracket is nonnegative and equals $2\sinh M$ for negative spin when $d_{r-1}=d_r=1$. For the projector $P$ onto just these interior sites and negative spin, insert $v=L_f^{-1}P b$ and use Cauchy–Schwarz to obtain
$$
 \|P L_f^{-1}P\|\le(2\sinh M)^{-1}.
 \tag{2}
$$
No pin or spatial regularity assumption enters this estimate.

As an exact check I used the actual six-slice charged [Wilson temporal-hop matrices][charged] with spatial phases $(1,i,-1,-i,1,-1)$ and $f=(0,1,2,3,2,1)$. The conjugating diagonal has rational entries $(2593/2592)^{f(r)}$. For both real seam signs the Hermitian part equalled the displayed edge squares and diagonal residues entry by entry. On negative-spin sites $1,2$ both leading principal minors of $I-(2\sinh M)^2 (P L_f^{-1}P)^*(P L_f^{-1}P)$ were strictly positive by rational arithmetic.

**Two separated windows.** In the increasing arc choose windows of the same length $l=\lfloor N/24\rfloor$ displaced by $t=N/3$ or $N/3\pm1$, away from the corners and seam. Disjoint time support gives $\mathbb E_\mu\|\sum_{r\ {\rm in\ a\ window}}\xi_{r,\alpha}\|^2=\sum_r\mathbb E_\mu\|\xi_{r,\alpha}\|^2$. Apply (2) to the two sums and use Cauchy–Schwarz also in $\mu$. After (1) and translation invariance, the result bounds the sum of all $l^2$ positive $e^{Mu}G_{\sigma,`}(u)$ by $C_m l g^2$. Their mean lag is $t$. Reflection positivity gives a positive spectral sum of exponentials, so $u\mapsto e^{Mu}G_{\sigma,`}(u)$ is convex on these separated lags. Jensen gives $e^{Mt}G_{\sigma,XX}(t)\le C_m g^2/l$ for each of the two spins, including both neighbors.

**Sum over all forward lags.** Put both test sums on the same interior time interval of length $J=\lfloor N/2\rfloor-1$. Take its endpoints away from the physical fermion seam. Equation (2) bounds the absolute value of the signed integrated total by $C_m Jg^2$. For each reverse lag $-u<0$, the weighted inverse has factor $e^{-Mu}$. The original unweighted $\|D_m^{-1}\|\le1/m$ controls its spatially normalized expectation by $C_mg^2e^{-Mu}$ per pair; separation and its reflection sign are immaterial for this upper bound. All reverse lags therefore cost at most $C_m Jg^2$. The lags $0,1,2$ have the same total bound, covering every possible contact of original clover supports. All remaining forward terms have the fixed sign in (1). With their precise multiplicities this gives
$$
 \sum_{u=3}^{J-1}\left(1-\frac uJ\right)e^{Mu}G_{\sigma,XX}(u)
       \le C_m g^2,\qquad (\sigma,X)=(+,E),(-,B).
 \tag{3}
$$
In particular one can sum without the triangular weight up to $\lfloor bN\rfloor$ for each fixed $0<b<1/2$, with constant depending on $b$.

For either diagonal let $\nu_{3,N}$ be its original positive transfer-frequency measure at lag three, multiplied by $e^{3M}$, so $e^{Mu}G_{\sigma,XX}(u)=\int e^{-(u-3)(E-M)}\,d\nu_{3,N}(E)$. Restrict (3) to $3\le u\le\lfloor J/2\rfloor$. For $M\le E\le M+1$ the finite geometric sum is bounded below by a common positive constant times $\min(N,1/(E-M))$, taking value $N$ in this minimum at $E=M$. For $E\le M$ it is at least a constant times $N$. Consequently
$$
 N\nu_{3,N}((-\infty,M])+
 \int_{(M,M+1]}\min\!\left(N,\frac1{E-M}\right)d\nu_{3,N}(E)
 \le C_m g^2 .
$$
In particular $\nu_{3,N}((-\infty,M+\delta])\le C_m g^2(\delta+1/N)$ for $0\le\delta\le1$. A lower comparison with the dominant diagonal at the same physical time is still required for either relative spin inequality in the Ward sign test.

[worker]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/projected_planes.hpp#L35-L69
[spin]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/positive_endpoint_spin_derivatives.md
[charged]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/check_endpoint_spin_derivatives.py
