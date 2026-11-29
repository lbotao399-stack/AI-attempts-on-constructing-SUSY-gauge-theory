# A regular Ward zero after arbitrary October observations on a flux neighborhood

Issue 149, Wilson–Majorana B08.3. Li Botao, human operator. OpenAI Codex, calculation. Input `48658790634c3936f950dbc0ee32a05617b40db6`. At every admitted period there is one mass-independent, gauge- and translation-invariant open set of positive Haar measure on which two independently observed October gauge histories still give opposite physical endpoint signs and a simple interior mass zero. The observation can specify the whole coarse field. The proof also allows a joint positive likelihood for the two histories. The unrestricted physical numerator includes the integral outside this set.

### Original links and unaveraged rows

Fix $3\mid N$, $N\ge36$, $t=N/3$. Start with the [quantized static flux](../reviews/cartan_fields.md) in the spatial $12$ plane. Its magnetic clover is $b=2\sin(2\pi/N^2)$ in color three. Choose the integer $k\equiv1\pmod3$ nearest to $N/4$, using the smaller in a tie. With $\omega=2\pi k/N$ we have $|\omega-\pi/2|\le3\pi/N\le\pi/12$. Multiply the three spatial links, in order, by $\exp(-i\sigma_3\phi_j(s))$ at time $s$, where $j=0,1,2$ enumerates the three spatial axes. Set $\phi_j(0)=0$ and
$$
 \phi_j(s+1)-\phi_j(s)=\arcsin\!\left(\varepsilon\sin[\omega(s+jN/3)]\right),
 \qquad \varepsilon=2^{-24}N^{-3}.
$$
The involution $s\mapsto-s-2jN/3$ modulo $N$ pairs opposite increments. Thus all three phases close exactly. The magnetic plaquettes are unchanged. The four electric leaves in each plane give
$$
 e_j(s)=2\varepsilon\cos(\omega/2)\sin[\omega(s+jN/3-1/2)] .
$$
The three phase shifts are $0,2\pi/3,4\pi/3$ modulo $2\pi$. At *each* origin, the ordinary spatial scalar product of the electric clovers at times $s,s+u$ is $h_u=H\cos(\omega u)$, where $H=6\varepsilon^2\cos^2(\omega/2)$. This follows by adding the three double-angle cosines, whose sum is zero.

The neutral adjoint component is free. Its spatially constant sink selects zero spatial momentum even for the original point source. For bare mass $|m|\le1/2592$ write $a=1+m$ and denote the two antiperiodic propagators at separation $t$ by
$$
 g=\frac{a^{N-t-1}}{1+a^N},\qquad f=-\frac{a^{t-1}}{1+a^N}.
$$
The two entries of each current row are its ordinary spin trace and its trace with $\gamma_0$. The magnetic part of the mass row is $c^B=2b^2(g+f,g-f)$. The electric part is $c^E=2h_t(g+f,-g+f)$. In the centered temporal difference define
$$
 A=\tfrac12(h_{t+1}/a-a h_{t-1}),\qquad
 B=\tfrac12(a h_{t+1}-h_{t-1}/a),\qquad L=(a-a^{-1})/2 .
$$
Direct multiplication gives $\tau=2(fB-gA,fB+gA)$ and $s=-Lc^B-\tau$. In particular the full six reduced rows are constant on the spacetime-translation and vertex-gauge orbit, before any averaging. The electric trace of two unequal spatial directions and every magnetic-electric cross trace vanish in both projections. [Symbolic Clifford calculation](check_rotating_flux.py)

For the directed determinant $\widehat\delta=c_1\tau_2-c_2\tau_1$ and numerator $P=s_2\tau_1-s_1\tau_2$, their orbit values therefore obey
$$
 D_B=8b^2(g^2 A+f^2 B),\qquad D_E=8h_tgf(A+B),\qquad
 \widehat\delta_*=D_B+D_E,\qquad P_*=L D_B .
$$
Here $D_B,D_E$ denote the respective contributions of $c^B,c^E$ to the determinant, with the complete mixing row in each. Since $\omega t=2\pi k/3$ we have $h_t=-H/2$. The half-difference $(h_{t+1}-h_{t-1})/2$ equals $-H\sin(2\pi/3)\sin\omega\le-3H/4$, and the average of the two terms has absolute value at most $H$. Hence $-2H\le A,B\le-H/2$. Both determinant contributions are negative, since $gf<0$. For $E=|\log a|$, either $|g|$ (when $a\ge1$) or $|f|$ (when $a\le1$) is at least $e^{-Et}/4$. Using $b\ge8/N^2$ and $H\ge\varepsilon^2$ gives
$$
 |\widehat\delta_*|\ge |D_B|\ge 2^{-50}N^{-10}e^{-2Et}.
$$

### Perturbation at a point source

Take the union of sup-link quaternion-chord balls of radius $r=2^{-500}N^{-64}$ about this orbit. Spanning-tree gauge fixing gives it Haar probability at least $(r^3/16)^{3N^4+1}$. The static charged inverse has time-block norm at most $2^{12}N e^{-E\operatorname{dist}(v,w)}$ and global norm at most $N$, by the [static magnetic calculation](../reviews/translated_flux.md). The added Cartan phases satisfy $|\phi_j(s)|\le2N\varepsilon$. Their temporal range is zero in the Wilson stencil and their total perturbation norm is at most $12N\varepsilon$. Indeed each directional hop splits into orthogonal spin projections and each adjoint rotation changes by at most twice the phase. This preserves invertibility all along the interpolation from the static field. A further link perturbation on the ball changes the stencil by at most $16r$. The inverse norm stays below $2N$ and the original oriented Pfaffian is positive.

Weight every time block by $e^{E\operatorname{dist}(v,w)}$. The largest row sum of weighted block norms is submultiplicative and bounds a product's block supremum when multiplied by the right factor's block supremum. The static row bound is $2^{12}N^2$. The additional phases have weighted row bound $12N\varepsilon$ and the ball perturbation has bound $32r$. Their sum times $2^{12}N^2$ is less than $1/2$. Thus each rotating-field or ball inverse has weighted block supremum below $2^{13}N$ and weighted row sum below $2^{13}N^2$. The resolvent identity bounds their block difference by $2^{31}N^3 r$. A mass derivative replaces an inverse by minus its square. With one free time sum the squared inverses have weighted block bound $2^{26}N^3$, and their difference is bounded by $2^{45}N^5 r$.

For each of the six original reduced rows $X$, let $X_*$ be its common orbit value. The summed sink has norm at most $12N^{3/2}$, the point source at most $12$. Their changes are bounded by $48N^{3/2}r$ and $48r$, respectively. The spin trace costs four, and a centered difference costs at most $e^E<2$ after restoring the common separation. Multiplying the preceding estimates yields
$$
\begin{aligned}
 |X|,|X_*|&\le2^{32}N^3e^{-Et},&
 |X-X_*|&\le2^{55}N^5r e^{-Et},\\
 |\partial_m X|,|\partial_m X_*|&\le2^{49}N^5e^{-Et},&
 |\partial_m(X-X_*)|&\le2^{75}N^7r e^{-Et}.
\end{aligned}
$$
The same magnitude and first derivative bounds hold for the magnetic mass row at the witness, by retaining its magnetic endpoint maps alone.

### Two independently observed histories

Restrict each fine history to this tube. Multiply their product Wilson weight by any mass-independent nonnegative integrable likelihood of positive integral on the pair. Include both original positive Pfaffians and normalize. This permits two different fixed coarse outputs or an observation coupling the histories. At fixed penalty and gauge coupling the October gauge transition is mass independent. Its normalized density is a positive sum over the shared tags. Integration over earlier outputs preserves positivity, and at fixed finite depth its density is bounded on the finite product. [October density and normalization](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/october/OctoberOutputComparison.lean)

Form $P,\widehat\delta$ by averaging their ordered two-history kernels. On each pair, subtract its constant orbit reference and telescope the two row products. The absolute error in either kernel is at most $2^{90}N^8 r e^{-2Et}$. Differentiating the normalized integral adds a covariance with half the sum of the two traces of $D_m^{-1}$. This multiplier has magnitude at most $24N^5$ by the global inverse bound. Subtract the same constant reference before forming the covariance. The derivative errors are then bounded by $2^{120}N^{13}r e^{-2Et}$, using the point-source derivative estimates in the differentiated products. In particular $|D_B'|\le2^{84}N^8 e^{-2Et}$ from the reference magnetic and mixing rows. These estimates contain no division by the likelihood of an observation.

The determinant is strictly negative with $|\widehat\delta|\ge2^{-51}N^{-10}e^{-2Et}$. Dividing the numerator error by $D_B$, and differentiating that quotient, gives
$$
 \left|P/D_B-L\right|\le2^{140}N^{18}r,\qquad
 \left|\partial_m(P/D_B)-L'\right|\le2^{283}N^{36}r .
$$
Since $L'=(1+a^{-2})/2>3/4$, the derivative of $P/D_B$ exceeds $1/2$. This quotient has the sign of the bare mass at its two endpoints and a unique simple zero between them. Thus $P/\widehat\delta$ has a unique simple zero and
$$
 |m_{\rm root}|\le2^{141}N^{18}r=2^{-359}N^{-46}.
$$
These are results for the original observable integrated over the specified neighborhood. The signed contribution from the rest of the compact gauge space is still open.

The [independent analytic review](../reviews/rotating_flux.md) obtains strict monotonicity of the physical ratio on the larger tube of radius $2^{-400}N^{-40}$.
