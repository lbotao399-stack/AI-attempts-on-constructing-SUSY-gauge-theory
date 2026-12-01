# Complex fine sources at real backgrounds and separated Ward derivatives

Issues 85 and 149, Wilson–Majorana B08/C14. Li Botao and OpenAI Codex, input `8005d7a`. Use all original fine clovers, any centered outgoing clovers, their unchanged source units, signed vacuum and source norm of the [fine mean-map theorem](fine_clover_mean_map.md). At $m=-12/(25\beta)$ fix $C=768$ and any real source $J$ in its real positivity ball. Put $W=\|J\|^2$ and
$$
 L(W)=\sqrt{8C[1+\log(2\sqrt2)+2CW]} .
$$
For a real imaginary-source direction $V$ the original normalized generating function obeys
$$
 \operatorname{Re}\frac{Z(J+iV)}{Z(J)}\ge1-L(W)^2\|V\|^2 .
$$
In particular $Z$ has no zeros at these complex sources when $L(W)\|V\|<1$. The transverse radius decays at most inversely in $1+\|J\|$.

**Real tilt of the absolute vacuum.** Write $X$ for the real clover exponent at $J$ and $Y$ for the exponent in any real unit direction. Under the normalized absolute probability $\nu$ the [joint source estimates](fine_clover_mean_map.md) give $\mathbb E e^{sX}\le2e^{Cs^2W}$ and $\Pr(|Y|>u)\le4e^{-u^2/(4C)}$. Both exponents have mean zero. Under $d\nu_J=e^X d\nu/\mathbb E_\nu e^X$, Jensen and Cauchy–Schwarz give
$$
 \nu_J(|Y|>u)\le\min\{1,2\sqrt2 e^{2CW-u^2/(8C)}\},
 \qquad \mathbb E_{\nu_J}Y^2\le L(W)^2.
$$
For the second inequality integrate the tail of $Y^2$ up to and beyond $8C[\log(2\sqrt2)+2CW]$. If $\varepsilon$ is the incoming normalized negative variation, its sign event under $\nu_J$ has probability at most $\sqrt{2\varepsilon}e^{2CW}$. On the real ball this is at most $1/4$. Consequently the total variation measure of the normalized signed tilt is bounded by $2\nu_J$. Now $0\le1-\cos v\le v^2/2$ gives the displayed real-part inequality. The gradient of $\log Z$ in the real dual norm is at most $2L(W)$ by Cauchy–Schwarz.

**Complex derivatives at a real background.** Take $\|J\|\le R-1$ where the entire real radius-$R$ ball satisfies the positivity condition. Set $L=L((\|J\|+1)^2)$ and $r=1/(4L)$. For a complex perturbation $H$ of norm at most $r$, integrating the real gradient bound gives
$$
 e^{-1/2}\le Z(J+\operatorname{Re}H)/Z(J)\le e^{1/2}.
$$
At this real point the imaginary perturbation has relative real part at least $15/16$ and relative modulus at most two. The ratio $Z(J+H)/Z(J)$ lies in the right half-plane, with real part at least $(15/16)e^{-1/2}$ and modulus at most $2e^{1/2}$. Its principal logarithm has modulus less than three. For the $k$th connected clover coefficient at $J$, Cauchy's bound on a complex line gives $3k!r^{-k}$ in any repeated unit direction. In $k$ possibly different unit directions the polydisc with radii $r/k$ gives $3(k/r)^k$ for the mixed derivative.

**Original Wilson–Majorana Ward products.** At $t=N/3$ let $P(J),\widehat\delta(J)$ denote the raw ordered numerator and determinant with the source exponential in each independent history, divided here by the square of the original *unmarked* signed vacuum. Division by $Z(J)^2$ then gives the products normalized by the source-tilted partition. For every fixed $0<b<29/100$ put $e^\alpha=1+b/\beta$. At any of the physical lags $u=t,t\pm1$, a single undivided fine clover–gluino Ward row divided by the unmarked vacuum has absolute integral at most
$$
 C_b\beta^{-1/2} e^{-\alpha u}
     \exp(C\|\operatorname{Re}(J+H)\|^2).
$$
To see this, hold the fine field fixed when integrating the modulus of the centered outgoing exponential. Its factor is bounded by $e^{C\|\operatorname{Re}(J+H)_{\rm out}\|^2}$ uniformly in that fine field. For the original inhomogeneous fine source alone, the [time-sheet cofactor estimate](clover_gluino_sheet_sources.md) gives $C_b\beta^{-1/2}e^{-\alpha u}$ times $\exp(4C_*\|\operatorname{Re}(J+H)_0\|^2)$, with $C_*=2+6\log2<C/4$. The fine source has its ordinary square-sum norm. This retains the point source, the spatially summed sink and the complete original current.

Across the complex radius-$r$ ball the tilted partition has modulus bounded below by a positive absolute constant, by the real vacuum bound and the real-part inequality above. Multiplying two independent row estimates for every term then gives, for either normalized product and every list of $k$ complex unit source directions, an absolute mixed derivative bound
$$
 C'_b\beta^{-1} \exp\!\big[2C(\|J\|+1)^2-2\alpha(t-1)\big]\,(k/r)^k .
$$
At $k=0$ the last factor is one. Fix any $c>0$ with $24Cc^2<c_0$ from the [negative-mass sign comparison](inhomogeneous_angular_frame_tails.md) and use $R=c\beta$. If $k=k_N$ obeys $k_N\log[(k_N+1)(1+\beta)]=o(N/\beta)$, the upper logarithmic rate of these absolute derivatives at speed $N/\beta$ is at most $-29/150$, uniformly in $\|J\|\le c\beta-1$, directions and admissible outgoing steps. Indeed $r^{-1}\le C'(1+\beta)$, $\beta^3/N\to0$ and $\beta\log(1+b/\beta)\to b$. Send $b$ up to $29/100$. In particular $k_N=\lfloor N/\beta^{2+\eta}\rfloor$ is allowed for any fixed $\eta>0$. The bound controls absolute derivatives of the complete products. Determining their ratio still requires a lower bound with the correct relative signs.
