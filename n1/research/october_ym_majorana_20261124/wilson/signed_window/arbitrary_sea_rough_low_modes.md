# Rough curvature and the singular-subspace trace at arbitrary vanishing Wilson sea mass

Human operator Li Botao. Calculation by OpenAI Codex. Use the original cubic thermal Wilson–Majorana action, $V=N^4$, $g^2=K/\log N$, $\beta=4/g^2$, and **any real** bare sea masses $m_N\to0$. This includes $m_N=-c_W g^2$. Let $P_{m_N}$ be the original oriented Pfaffian, $F_j$ the unnormalized complementary tensor comass of source degree $2j$, and allow any $j=j_N=o(V)$. Write $\mathbb E_{\rm g}$ for the original pure Wilson probability, and $\mathbb P_j$ for its probability reweighted by $F_j$. The normalized physical signed vacuum in these units is $\mathbb E_{\rm g}P_{m_N}>0$.

With $Y_p=\beta(1-\operatorname{tr}_{\bf2}U_p/2)$, for *every* sequence $T_N\to\infty$ and fixed $a>0$ one has
$$
 \limsup_{N\to\infty}\frac1V\log
 \frac{\mathbb E_{\rm g}\!\left[F_j\mathbf1_{\{\sum_{p\ {\rm faces}}Y_p\mathbf1_{Y_p>T_N}>aV\}}\right]}{\mathbb E_{\rm g}P_{m_N}}
 \le -a/2 .                                                        \tag{1}
$$
The consequence for normalized low Wilson modes holds also with the physical valence mass equal to this negative sea mass. For $Y(x)$ the maximum over incident elementary plaquettes, write $P$ for the full left or right singular projection up to $u$ at mass $-\delta$. The original terminal positive pin is also allowed, uniformly in its preceding histories. If $\delta+u\le M/\beta$, then
$$
 \frac{\beta T_N}{V}\,\mathbb E_j\operatorname{Tr}(P\mathbf1_{Y>T_N}P)\longrightarrow0
 \quad( T_N\to\infty,\ T_N\le2\beta).                              \tag{2}
$$
In particular at a fixed hard defect $1-q_p>h>0$ the trace has mean $o(V/\beta^2)$ for the original absolute vacuum or any of these subextensive normalized source-comass laws. At any fixed $a>0$ the exceptional absolute source weight where the quantity inside (2) after its prefactor exceeds $a$ is at most $e^{-c_{M,a}V}$ **divided by the actual physical signed vacuum**. This says that the number of low singular directions with a fixed positive hard-site mass is $o(V/\beta^2)$ in mean, the scale of the full deterministic upper rank. It need not bound the first localized pair individually.

**Transfer of pure exponential rates.** Write $f_0$ for the free massless pressure integral on the right of [the signed pressure theorem (1)](fermion_pressure_comparison.md). Uniformly on $E/V\le\beta^{-1/2}$, with $E=\sum_p Y_p/\beta$ the Wilson energy, one has
$$
 \limsup_N\ \sup_{E/V\le\beta^{-1/2}}\frac{\log F_j}{V}\le f_0 .
$$
Indeed the original absolute tensor is the product of the $6V-j$ largest paired singular amplitudes. Clip all amplitudes below a fixed $0<r<1$ to $r$. The upper bound on its log is the complete clipped log plus $j|\log r|$, also at exact kernels. Uniformly approximate the clipped log of the squared singular value on $[0,81]$ by a polynomial. Each trace walk of fixed length is nonwinding for large $N$. Its difference from the flat trace, averaged over all start sites, is at most $C_{\rm word}\sqrt{E/V}$ by its finite plaquette filling, the adjoint chord bound and Cauchy–Schwarz after translation. The scalar coefficients converge to their massless values as $m_N\to0$. Thus at fixed clip the uniform upper integral tends to its free clipped counterpart, with the $j/V$ loss vanishing. Sending $r\downarrow0$ gives $f_0$ by integrability of the logarithm at the free origin. This is the pressure theorem's polynomial argument before taking an expectation.

On $E>V\beta^{-1/2}$ use $F_j\le9^{6V}$ and retain half the pure Wilson weight. The [pure pressure ratio](pure_su2_pressure_ratio.md) at half stiffness and the physical signed pressure imply that this entire region's positive $F_j$ numerator divided by the signed vacuum is at most $\exp[-V\sqrt\beta/2+O(V)]$. Hence any gauge event whose pure probability has upper exponential rate $-c<0$ per site has the same upper rate bound on its full positive source numerator divided by the signed vacuum. This transfer is valid for a different event at each $N$. In addition $\mathbb E_{\rm g}F_j\ge9^{-j}\mathbb E_{\rm g}|P_{m_N}|\ge9^{-j}\mathbb E_{\rm g}P_{m_N}$, so the same upper rate applies to $\mathbb P_j$. At fixed comparable changes of the spatial and temporal stiffnesses the whole discussion applies verbatim, replacing $E/V$ by the same comparable energy cutoff. In particular the full pressure of $F_j$, relative to its pure reference, also converges per site to $f_0$ there.

**The pure tilted tail.** Under the pure Wilson measure, the [temporal electric kernel bound (4)](temporal_plaquette_transfer.md) applies using any axis as time, with exact rotation symmetry and no fermions. Using four axes in Hölder, each marked plane occurs twice. As in [the general comass calculation](rough_curvature_low_modes.md), this gives
$$
 \mathbb E_{\rm g}\exp\left(t\sum_{p\in A}Y_p\right)
 \le (1-2t)^{-3|A|/4}\qquad(0<t<1/2)
$$
for every set $A$. Take $0<s<t<1/2$. On a single plaquette,
$$
 0\le e^{sY_p\mathbf1_{Y_p>T_N}}-1\le e^{-(t-s)T_N}e^{tY_p}.
$$
Expand the product over the $6V$ different faces and apply the preceding all-set estimate to each subset. This bounds the logarithm of its pure exponential moment divided by $V$ by $6\log[1+(1-2t)^{-3/4}e^{-(t-s)T_N}]\to0$. Markov gives the pure rate at most $-sa$. Transfer to the physical signed denominator as above, and take $s\uparrow1/2$ to obtain (1). In particular under the actual positive normalized comass laws the mean of $V^{-1}\sum_p Y_p\mathbf1_{Y_p>T_N}$ tends to zero: outside any fixed $a$ its deterministic maximum $12\beta$ times the exponentially small probability tends to zero. This supplies uniform integrability of the scaled hard tails of a single translated face, including at the negative on-shell mass.

**Projector estimate.** The [all-field single-site bound (1)](../mass_root/physical_low_rank.md) gives $\|E_xP\|^2\le C_M/\beta$ on every gauge field and for every allowed terminal pin. Here $E_x$ is evaluation on all twelve spin/color entries at $x$. Hence
$$
 \frac{\beta T_N}{V}\operatorname{Tr}(P\mathbf1_{Y>T_N}P)
 \le \frac{12C_M T_N}{V}\#\{x:Y(x)>T_N\}
 \le \frac{48C_M}{V}\sum_{p\ {\rm faces}}Y_p\mathbf1_{Y_p>T_N} .
$$
Each face has four corners. Applying (1) and the preceding mean conclusion proves (2) with the stated signed-normalized tail. By the variational counting bound the number of eigenvalues above $s>0$ in the compressed site indicator $P\mathbf1_{Y>T_N}P$ is at most its trace divided by $s$. These estimates concern the profile of the original near-zero subspace sampled at the true mass, without assigning a sign to arbitrary negative-mass configurations or removing any exact zero modes.

The same pressure proof also determines the first moment of the **absolute** source-weighted local plaquette at any $m_N\to0$, $j=o(V)$: $\mathbb E_j Y_p\to3/4$. For spatial and temporal planes separately, vary all three stiffnesses in that group by the common factor $1+z$. The log of the positive comass partition divided by $V$ is convex in $z$. Its difference from the pure log ratio tends to zero at every fixed $|z|<1/2$ by the preceding clipped pressure comparison and the lower physical pressure bound. The [pure three-plane pressure secants](physical_plaquette_coefficient.md) have linear coefficient $-9/4$ at zero with a quadratic remainder uniform for small $z$. Convexity squeezes the derivative to $-9/4$. Translation and spatial permutation symmetry of the complementary comass yield the claimed single-plaquette value for each type. The earlier signed first moment and this positive absolute source moment concern distinct normalizations outside the sign window.
