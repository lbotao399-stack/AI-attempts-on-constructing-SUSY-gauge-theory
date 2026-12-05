# Coulomb coefficient of growing rectangles on the running overlap lattice

Issue #305, C14/C16. Li Botao, operator. OpenAI Codex, calculation. On the original thermal family $N=32\cdot3^j$, $V=N^4$, $\beta=4\log N/K_0$, take $R=\lfloor\beta^{1/10000}\rfloor$ and $T=\lfloor\beta^{1/1000}\rfloor$. Write $W_{R,T}=\operatorname{Tr}(U_{R,T})/2$ for the fundamental Wilson rectangle with spatial width $R$ and temporal extent $T$. Under the massless vacuum,
$$
 \lim_{j\to\infty}\frac{\beta R}{T}
       \log\frac{\langle W_{R,T}\rangle}{\langle W_{2R,T}\rangle}
   =\frac{3}{8\pi}.                                                   \tag{1}
$$
The same statement holds under pure gauge, under the vacua of mass $0\le m\le M/N$ for fixed $M$, and under the complete physical top insertion with a uniformly sampled base site. The widths, times and cutoff in (1) vary in a **single** limit. Both side lengths in physical units tend to zero. The powers are chosen to stay within the proved errors of the open-box comparison.

## Quantitative local comparison

Use the energy $E$, box side $L=\lfloor\beta^{1/32}\rfloor$, internal log bound $d=C_0L\beta^{-2/5}$ and common energy shell from the [energy](running_energy_law.md) and [local Wilson](running_local_wilson_law.md) proofs. In this section write $l$ for either width $R,2R$ and $s=T$; also allow $l=s=1$ in any plane. Put $Y=\beta(1-W_{l,s})/s$ and use the matrix variable $\sqrt{\beta/s}(U_{l,s}-1)$, whose squared operator norm is exactly $2Y$. The Gaussian comparison for that matrix is a three-component centered Gaussian with independent colors, obtained by pairing the $l s$ oriented faces of its rectangular filling with the periodic projected curl and dividing by $\sqrt s$.

Let $f$ be a common-conjugation-invariant real test bounded by $B$, Lipschitz with constant $k$ in matrix norm. Let $B\le C(1+\log\beta)$, $k\le C\sqrt{1+\log\beta}$. At a uniformly sampled site on each of the stated laws, its true expectation differs from its periodic Gaussian expectation by at most $C_M\beta^{-1/100}$. Here constants can depend on the two fixed test bounds. The proof keeps the dependence on the growing contour as follows.

Let $S$ be the spatial and temporal sum of the readings. In each open box discard base sites whose filling leaves the box; their fraction is at most $C(l+s)/L$. On good boxes the deviation of the group product from its linearized sum in operator norm is at most $C(l+s)^2d^2$, by the product expansion and $(l+s)d\to0$. The linear map from the periodic or open face vector to the list of normalized filling sums has norm at most $l\sqrt s$ by summing $ls$ shift operators and dividing by $\sqrt s$. The Gaussian concentration exponent for the centered tilted sum is thus bounded above by $C t^2 k^2 l^2s V$. Coupling the open and periodic projections by the same normals costs at most $C k l\sqrt{s/L}$ in the mean per site, by their rank comparison. For $|t|B\le1$ the bad tilted box is bounded relative to its tilted Gaussian by $\exp(-\beta^{1/5}/4)$ for large $N$, uniformly in these contours. On the true energy shell, the relative density cost for passing to any of the stated laws is $\exp(C_M V\beta^{-1/40})$. Outside the shell the integral relative to its own denominator can be made at most $e^{-4V}$ before tilting, using the [pressure upper-shell argument](massless_relative_pressure.md) with sufficiently large shell threshold. Tilting the bounded observable costs at most $e^V$ there and the pure-gauge moment is at least $e^{-V}$. Thus the same log moment upper comparison applies on each original law, with additional error $C_M V\beta^{-1/40}$.

Use Jensen on the upper moment comparisons for both signs of $t=\beta^{-1/80}$. After division by $|t|V$, the errors in comparing the true site mean to its periodic Gaussian mean are bounded in sum by
$$
 C_M\frac{\beta^{-1/40}}{|t|}+C|t|k^2l^2s
 +CB\frac{l+s}{L}
 +C k\sqrt{\beta/s}\,(l+s)^2d^2
 +C k l\sqrt{s/L}.                                                   \tag{2}
$$
This includes the cost of omitted Gaussian sites. Since $l\le2\beta^{1/10000}$ and $s\le\beta^{1/1000}$ with $l+s\le C s$, every term is bounded by $C_M\beta^{-1/100}$ eventually. This proves the comparison for bounded tests.

## The finite Gaussian variance

Write $a_\mu=4\sin^2(k_\mu/2)$ for the four nonnegative differences at a periodic gauge momentum $k$. Write $a_{\rm sp}$ for the sum of the three spatial differences. Fourier sums below are normalized counting means, with the zero mode omitted from an inverse Laplacian. The oriented current of a rectangle has two temporal edges of length $s$ and two spatial edges of length $l$. Formula (1) of the local Wilson law gives, after division by $s$, a single-color variance equal to the sum of the temporal and spatial terms. The temporal term is the momentum mean of
$$
 \frac{|1-e^{ilk_1}|^2}{a_{\rm sp}+a_4}
       \frac1s\left|\sum_{h=0}^{s-1}e^{ihk_4}\right|^2 ,
$$
where the sum enumerates temporal steps. The spatial term has spatial geometric sum of length $l$ and factor $|1-e^{isk_4}|^2/s$; it is at most $C l^2/s$ since the four-dimensional mean of the inverse Laplacian is bounded. To see the latter bound, group nonzero integer momenta of maximal coordinate magnitude $h\le N/2$ into shells. At most $Ch^3$ points have that magnitude, and their inverse Laplacians are at most $C N^2/h^2$. The same argument in three dimensions bounds the spatial mean of $1/a_{\rm sp}$ uniformly.

In the temporal term replace $a_{\rm sp}+a_4$ by $a_{\rm sp}$; the numerator is zero at spatial momentum zero. The difference in the spatial mean before the temporal geometric factor is bounded by $C l^2 a_4$, because $|1-e^{ilk_1}|^2\le l^2 a_{\rm sp}$. The temporal mean of the geometric factor is one and its mean after multiplication by $a_4$ is $2/s$, by orthogonality for $1\le s<N$. It follows that the variance differs by at most $C l^2/s$ from the spatial mean of $|1-e^{ilk_1}|^2/a_{\rm sp}$. In particular all rectangle variances used here are bounded, since that mean is bounded by four times the spatial mean of $1/a_{\rm sp}$ and $l^2/s$ is bounded.

For the growing rectangles the spatial mean differs by $o(1/R)$ from its integral on $[-\pi,\pi]^3$ with density $(2\pi)^{-3}$. In the ball $|k|\le 2N^{-1/8}$ both the integral and cell sum are bounded by $C l^2 N^{-3/8}$, using the same numerator inequality. Outside $|k|\le N^{-1/8}$ the quotient has gradient bounded by $C(l N^{1/4}+N^{3/8})$, which bounds the Riemann error after multiplication by $C/N$ on cells disjoint from the ball. Define the three-dimensional lattice Green function at integer distance $l$ along axis one by the Fourier integral of $\cos(lk_1)/a_{\rm sp}$. Denote this value by $G_3(l)$. The single-color variance for $l=R,2R$ is consequently
$$
 2[G_3(0)-G_3(l)]+O(l^2/T)+o(1/R).                                  \tag{3}
$$

## Removal of the Wilson cutoff in the test

Choose $K=A\log\beta$ with $A$ large enough that for each comparison Gaussian the expected excess of its squared norm divided by two above $K-1$ is at most $C\beta^{-1/100}$. This is possible by the uniform variance bound and the elementary Gaussian exponential moment. The clipped reading $\min(Y,K)$ and the tail test $\min(1,(Y-K+1)_+)$ have bounds and Lipschitz constants as in (2), since $Y$ is half the squared matrix norm. For unit plaquettes the exact one-color Gaussian variance is $(1-N^{-4})/2$ by permutation symmetry in the periodic Fourier sum. The sum of the six clipped plaquette means is thus at least $(9/2)(1-N^{-4})-C_M\beta^{-1/100}$. Their true unclipped sum is $9/2+O_M(\beta^{-1/80})$ by the energy law. It follows from nonnegativity that each elementary rescaled deficit $Y_\square$ has
$$
 \langle Y_\square\,\mathbf1_{Y_\square>2K}\rangle
 \le2\langle(Y_\square-K)_+\rangle\le C_M\beta^{-1/100}.
$$
For the growing loop, the bounded tail test gives $\mathbb P(Y>K)\le C_M\beta^{-1/100}$, increasing $A$ if needed to bound the Gaussian tail probability as well. The rectangle is an ordered product of $ls$ transported plaquettes, so its chord is at most the sum of their chords. Cauchy–Schwarz gives $Y\le l\sum_{\square\ {\rm in\ rectangle}}Y_\square$. Uniform sampling of the base makes every translated plaquette have the same averaged law in that orientation. Splitting each plaquette at $2K$ therefore bounds $\langle Y\,\mathbf1_{Y>K}\rangle$ by $C_M l^2s(1+K)\beta^{-1/100}\le C_M\beta^{-1/125}$ eventually. Together with (2) on clipped readings, this proves that $\langle Y\rangle$ differs from three halves of the periodic one-color variance by at most $C_M\beta^{-1/125}$. In particular the Wilson expectation is positive for large $N$. Taylor's formula for its logarithm costs $C T/\beta$ after rescaling by $\beta/T$, uniformly for both widths. All of these errors multiplied by $R$ vanish, including $R l^2/T$ in (3).

## The spatial Green function coefficient

For transverse momentum $q=(k_2,k_3)$ define $\omega(q)\ge0$ by $2\cosh\omega=2+a_2+a_3$. For $q\ne0$ the one-dimensional Fourier coefficient of $(2\cosh\omega-2\cos k_1)^{-1}$ is $e^{-l\omega}/(2\sinh\omega)$, by summing the two geometric series in $e^{-\omega\pm ik_1}$. Thus
$$
 \lim_{l\to\infty} l G_3(l)
  =\frac1{(2\pi)^2}\int_{\mathbb R^2}\frac{e^{-|p|}}{2|p|}\,d^2p
  =\frac1{4\pi}.
$$
Indeed rescale $p=lq$; $\omega(q)/|q|\to1$, $\omega(q)\ge c|q|$ throughout the square, and the rescaled integrand is bounded by $Ce^{-c|p|}/|p|$. Finally the two log expectations, rescaled by $-\beta/T$, equal $3[G_3(0)-G_3(l)]+o(1/R)$. Their difference at $2R$ and $R$ proves (1). The same calculations give the limiting coefficient $3[G_3(0)-G_3(l)]$ at any fixed positive integer width and the stated growing time. The interacting coupling calibration at fixed physical distance in C16 remains open.

Signed by OpenAI Codex.
