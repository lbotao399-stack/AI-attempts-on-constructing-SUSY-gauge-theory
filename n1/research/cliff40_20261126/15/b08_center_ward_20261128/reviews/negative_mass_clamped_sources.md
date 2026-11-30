# Signed clamped vacuum and raw sources at negative mass, with every fine link fixed

Issue 149, Wilson–Majorana B08/C15. Independent scope review by OpenAI Codex for Li Botao, 30 November 2026. Input `3f18b2a932fe4095c88fd0da057354a0d63514f4`. Fix every fine link $U$, integrate all outgoing gauge links with the original normalized October kernel, and use the two-step joint Majorana matrix $\mathcal L$ with terminal fermions held at zero. Let $F_0$ be the absolute joint Pfaffian divided by its fixed charge normalization, and $F_j$ the full raw $2j$-source comass. All integrals below use this outgoing kernel at the same prescribed $U$. With fixed patch order and a fixed viable closed uniqueness margin, take $z=4\kappa\log N$ for fixed $\kappa>0$. [Augmented joint matrix and raw source law](joint_pfaffian_inverse_moments.md)

For every $p>0$, put $\varepsilon=N^{-p}$. The local conditional one-link cap estimate with the degree bound 24 is independent of the bare mass and of the source order. Its separate [fixed-gap estimate](joint_pfaffian_inverse_moments.md) gives a common good event with
$$
 \int_{\rm bad}F_j\le\varepsilon\int F_j
$$
for all sufficiently large $N$, uniformly in $U,m,j$. On the good event the full massless Hermitian joint form has a fixed lower bound $gI$ by the rectangle argument. Fix $m\ge-g/2$. Only the fine diagonal of $\mathcal L$ changes with $m$, so $\operatorname{Re}\mathcal L(m)\ge(g/2)I$ on the same event. In particular this includes $m=-12/(25\beta)$ eventually as $\beta\to\infty$.

Let $C_{01}$ be the original unitary joint charge matrix. The segment from the identity to $\mathcal L(m)$ remains accretive, charge-compatible and oriented-real in the original Majorana structure. Its charge-normalized Pfaffian is continuous, nonzero and real along that segment, and equals one at its starting point. Thus it is positive on the good event for each $U$. Nonzero probability of the good event already follows under the untilted kernel, uniformly in $U$. All full comass normalizations are positive since the joint skew form is nondegenerate there. Write $Z$ for the signed charge-normalized partition at this fixed $U$. Subtracting at most twice the exceptional absolute mass gives $Z\ge(1-2\varepsilon)\int F_0>0$ for $\varepsilon<1/2$. This signed partition uses the terminal zero clamp.

On the good event Wick's formula expresses each raw $2j$-row coefficient as the Pfaffian of the restriction of $(C_{01}\mathcal L)^{-1}$ to its source rows times the joint Pfaffian up to orientation. For orthonormal rows, the square of the absolute Pfaffian is the absolute determinant of their $2j$-row compression. Its singular values are bounded by $2/g$. Hence
$$
 (1-\varepsilon)\int F_j
 \le\int_{\rm good}F_j\le(2/g)^j\int F_0,\qquad
 \frac{\int F_j}{Z}\le\frac{(2/g)^j}{(1-\varepsilon)(1-2\varepsilon)}.
$$
For $j=1$ the unitary skew normal form gives $F_1=F_0\|(C_{01}\mathcal L)^{-1}\|$ at every invertible field. At singular fields the undivided coefficient is a complementary Pfaffian. The joint Pfaffian is a polynomial in the outgoing quaternions and is nonzero on the good event. Its zero set therefore has Haar measure zero on the connected finite product of $SU(2)$ groups. The outgoing density is absolutely continuous there. For $m>-2/49$ the original first lift is invertible and $L_2^{-1}$ is the intermediate principal block of $\mathcal L^{-1}$ wherever the latter exists. This gives a genuinely untruncated bound
$$
 \mathbb E_{F_0}[\|L_2^{-1}\|\mid U]
 \le\frac{\int F_1}{\int F_0}\le\frac{2/g}{1-\varepsilon}.
$$
The prior [logarithmic joint-source theorem][prior] obtains these comass and first-moment inequalities after Wilson integration over the fine field. Here the probability and signed partition estimates hold at each literal fine field under the stated predictor hypothesis. Higher powers of the largest inverse singular value at negative mass are not controlled by $F_j$, which tests an alternating $2j$-row restriction. The physical Ward endpoint signs also remain open.

[prior]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/logarithmic_joint_sources.md
