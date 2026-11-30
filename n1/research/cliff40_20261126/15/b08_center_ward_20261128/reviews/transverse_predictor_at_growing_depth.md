# Transport of an adjoint spinor and a gap at growing October depth

Issue 149, Wilson–Majorana B08/C15. Independent derivation by OpenAI Codex for Li Botao, 30 November 2026. Input `9bdfddadeb7de15385bcd472cf549bf213fb44ee`. Use centered factor-three blocks at a fixed original patch order $J$, with $R=3(J+3)$. Take viable choices with positive frame cutoff $\epsilon_f\le1/1024$ and positive predictor cutoff $\epsilon_p\le1/2$. The branch tests, paths, weights, tags and outgoing laws are those in the October source. The two numerical upper bounds can be imposed by shrinking the cuts of any original viable witness. [October definitions][patch] · [Source likelihoods and noises][block]

## Transport estimate without a term proportional to the spinor norm

On one patch let $t_x$ be a fine adjoint spinor and $\Delta$ the maximum norm of $\operatorname{Ad}(U_{xy})t_y-t_x$ on the fine bonds used below. Reverse bonds have the same bound. Work in the lifted patch with the thermal spin signs trivialized. The four complex color vectors of a spinor can be regarded as a tuple of eight real imaginary quaternions, since the transports are real and spin-independent. Use its Hilbert norm. Left and right multiplication by a quaternion have operator norm equal to its Euclidean absolute value on tuples. For the spinor $t$ at the patch center write $D_t(q)=qt-tq$ componentwise. It obeys the product rule and $|D_t(q)|=\|\operatorname{Ad}(q)t-t\|$ for unit $q$.

Use the source's centered axial frame $a_x$ at a fixed coordinate order and write $b_x=h_xa_x^{-1}$ for a minimizing frame. Its axial ordered transporter $M_{xy\ell}=a_x U_{xy\ell}a_y^{-1}$ is a loop at the center with at most $4R+8R+4R=16R$ fine bonds. Telescoping transported **site-dependent** spinors around this loop gives $|D_t(M_{xy\ell})|\le16R\Delta$. On the minimizing branch all $|M_{xy\ell}-1|\le\epsilon_f$. The normalized minimizer calculation in the [quantitative predictor-path proof](quantitative_predictor_paths.md) gives
$$
 F_x=\mathbb E_{y,\ell}\, b_yM_{xy\ell}^{-1},\qquad
 b_x=F_x/|F_x|,\qquad
 |F_x|\ge\sqrt{1-2\epsilon_f^2}-\epsilon_f .
$$
The expectation is uniform in patch sites and path orders. The diagonal self term in $F_x$ is a positive multiple of $b_x$, and the normalized root has $b_{\rm center}=1$. Thus $F_{\rm center}$ is a real scalar. Write $F_x=\bar b+\mathbb E_{y,\ell} b_y(M_{xy\ell}^{-1}-1)$. Subtracting the equation at the center before taking the commutator cancels $D_t(\bar b)$. The product rule and $|D_t(M^{-1})|=|D_t(M)|$ yield
$$
 (\sqrt{1-2\epsilon_f^2}-3\epsilon_f)\sup_x |D_t(b_x)|
 \le 2\sup_{x,y,\ell}|D_t(M_{xy\ell})| .
$$
At $\epsilon_f\le1/1024$ the bracket exceeds $2/3$. Hence $|D_t(b_x)|\le48R\Delta$. The centered axial transport has error at most $4R\Delta$, so $\|\operatorname{Ad}(h_x)t_x-t\|\le52R\Delta$. The fallback's two explicit axial paths give $12R\Delta$.

A connector joins two such frames with three fine bonds, hence its error in transporting the spinor at the next center to the current center is at most $(104R+3)\Delta$. This covers the selected-offset branch. On the best branch let $B$ be the weighted quaternion mean of all connectors. The fundamental cost has minimum $1-|B|$, so the best predictor is $B/|B|$ with $|B|\ge1-\epsilon_p\ge1/2$. The map $Y\mapsto Yt_{\rm next}-t_{\rm root}Y$ is real linear. Consequently the same transporter error for the predictor is at most $C\Delta$ with
$$
 C=208R+6 .
$$
This bound for the prediction has no additive multiple of the field norm. An actual outgoing bond of noise chord at most $\delta$ adds $2\delta\sup_x\|t_x\|$ because the adjoint difference is at most twice the fundamental chord.

## A good final cell

Let $k$ be the number of fermion blocks, $3^k\mid N$. At level $i$ use the original fine spinor restricted to the embedded level-$i$ vertices. For one final cell take all potential ancestral patches and connectors, irrespective of tags. In precursor coordinates a level-$i$ box of radius $s$ uses at most a box of radius $3s+O_R(1)$ at level $i-1$. Thus one can use boxes of radius $D_R3^{k-i}$ at each level, with a constant $D_R$ independent of $k$. In particular the fine halo has radius $D_R3^k$. The total primitive noise count is at most $H_R81^k$ by the geometric series of the level volumes. Require fundamental noise chords at most $\delta_k=1/(64C^k)$ on this footprint. Write $d=\sqrt{2W_{\rm halo}}$ for the fine covariant gradient norm there and $S$ for the largest fine-spinor point norm in the enclosing fine box. If $\Delta_i$ is the relevant level-$i$ edge error, then
$$
 \Delta_0\le d,\qquad \Delta_i\le C^i d+
       2\delta_k S\frac{C^i-1}{C-1},\qquad
 4\sum_{\substack{0\le i<k\\\mathrm{levels}}}\Delta_i
       \le4C^k d+S/8 .
$$
Every normalized average $Q_i/9$ is a contraction from the pointwise maximum norm to itself. Its action on the embedded fine spinor differs from its value at the parent center by at most $4\Delta_{i-1}$. For intermediate spinors divide $x_i$ by $(3\sqrt3)^i$. Their normalized first residual coefficients at level $i$ are $1/[\sqrt3(3\sqrt3)^i]$. Let $B_C$ be the Euclidean norm of all first residuals on the descendant sites of the final cell, and $H_C=\|(Q_kx_{k-1})_C\|$. Those coefficients have squared sum over $i\ge1$ equal to $1/78$. Iterating the normalized averages gives the root bound
$$
 \|x_{\rm root}\|\le\frac{H_C}{9(3\sqrt3)^{k-1}}+
        \frac{B_C}{\sqrt{78}}+4C^k d+S/8.
$$
A monotone fine path of length at most $4D_R3^k$ joins the root to each fine point of its halo. The norm triangle inequality and Cauchy–Schwarz give $S\le\|x_{\rm root}\|+\sqrt{4D_R3^k}\,d$. Absorb the root term; the resulting coefficient of $d$ is at most a constant depending only on $R$ times $C^k$. Applying the same fine path bound inside the single final cell and counting its $81^k$ fine sites gives
$$
 \|x_C\|^2\le K_R 81^k C^{2k}
       (H_C^2+B_C^2+W_{\rm halo}) .
$$
Here and below constants denoted by $K$ may be increased from one bound to the next. The fine halos, even if taken for every final center, have overlap bounded by a constant depending only on $R$, because those centers are $3^k$ fine spacings apart.

## Raw source weights and many anchors per rectangle

Assume $\beta$ and $\log N$ bound each other up to fixed positive constants and that all $k-1$ outgoing stiffnesses are bounded below by $c\beta$ and above by $C_0\beta$, for fixed $c,C_0>0$. Keep all fine links fixed. The weight can be the original outgoing law, the joint absolute clamped Pfaffian, or any norm of the full raw complementary source tensor. For the last two cases use the [backwards cap comparison and the degree-24 proof](finite_depth_joint_source_caps.md). From one specified flagged raw edge the forward region at the next level has radius at most $(s+K_R)/3+1$ in the next level's coordinates if its present radius is $s$. This follows because every affected output center must have an embedded position within a fixed patch-and-connector distance of the varying inputs; the extra unit covers incident bonds and rounding. Iteration bounds this radius by a constant depending only on $R$. A forward region therefore contains at most $K_R k$ variable raw outputs, with the necessary site and bond tags, independently of the levels at which the flags are placed. Projection from the universal cover handles cells near a periodic cut. For $b$ distinct flagged edges the union costs at most $K_R k b$ outputs even if some forward regions meet.

The cap comparison at fixed exterior first integrates the last retained raw outputs at their actual predictions. It then sums normalized bond and site tags and works backwards with later unrestricted Haar links fixed by Fubini. In the numerator each flag costs at least $c\beta\delta_k^2/2$. In the denominator each retained edge costs at most $K_R+(51/2)\log(1+C_0\beta)$ in its logarithm. Consequently the probability of those $b$ flags is at most
$$
 \exp\left\{-b\left[\frac{c\beta}{8192C^{2k}}-
                         K_R k(1+\log(1+C_0\beta))\right]\right\}.
$$
The constants are uniform in the mass, fine field and source order on every nonzero normalized fiber.

Partition the final-coordinate torus into rectangles with sides in $[A,2A]$, where $A=\lceil D_{R,p} C^{k/2}\rceil$. Choose at least $a_R A^4$ deterministic cells in each rectangle with disjoint ancestor footprints, for fixed $a_R>0$. For example use a Cartesian subgrid of fixed stride greater than $2D_R+3$ in final units. For each failing cell one can choose one bad edge in at most $H_R81^k$ ways. If at least half the $b$ chosen cells fail, the subset can be chosen in at most $2^b$ ways. Multiplying by that count and the flag choices leaves a bound $\exp(-c' b\beta C^{-2k})$ whenever $\beta C^{-2k}$ dominates $k\log(2+\beta)$. Its constant $c'>0$ is independent of $k,N$. In particular the condition holds throughout
$$
 k\le\frac{\log\beta}{\log(81C^2)},\qquad
 \beta C^{-2k}\ge \beta^{\log81/\log(81C^2)} .
$$
Choose the fixed $D_{R,p}$ sufficiently large for the union over at most $N^4$ rectangles to have failure probability at most $N^{-p}$. Along these cutoff sequences $3^k A$ grows at most polynomially in $\beta$, so all the enlarged rectangles embed eventually. At least half the selected cells in every rectangle pass on the resulting common event. In particular their fine sites occupy a fixed positive fraction $\nu_R$ of each rectangle, independent of $k,A$.

## The joint floor

If one uses only one passing cell, direct pointwise propagation across a rectangle gives a squared joint-norm coefficient $K_{R,p}A^4 81^k[C^{2k}+3^k A]$, hence $K_{R,p}(81C^4)^k$. The positive density of passing cells improves that estimate. On a rectangle write $G$ for their fine sites, $f=\|x\|$ sitewise and $\bar f$ for its scalar mean. The inequality $|G|\bar f^2\le2\|f_G\|^2+2\|f-\bar f\|^2$ gives
$$
 \|x\|^2\le (2/\nu_R)\|x_G\|^2+
                 (1+2/\nu_R)\|f-\bar f\|^2 .
$$
The scalar Neumann bound on fine rectangular sides at most $2A3^k$ and the covariant norm triangle inequality give $\|f-\bar f\|^2\le2A^2 9^k W_{\rm rect}$. Bound $\|x_G\|^2$ by summing the individual good-cell norm estimates. The local first residuals at each level partition between different final cells, the terminal rows are distinct and the fine halos have bounded overlap. Summing the rectangles yields a fine squared-norm coefficient at most $K_R[81^k C^{2k}+A^2 9^k]\le K_{R,p}(81C^2)^k$ in units of the global massless joint form. [Scalar Neumann and good-fraction estimate][scalar]

For all remaining levels the Hilbert-space contraction of $Q_i$ gives $\|x_i\|\le3^{-1/2}(\|x_{i-1}\|+\|Q_i x_{i-1}-\sqrt3x_i\|)$. The geometric sequence $3^{-i/2}$ has finite $\ell^1$ norm, so Young's inequality in the level index bounds the **sum of squared norms at all levels** by a constant times the fine squared norm plus the total squared residual. No factor of $k$ is lost. In particular on the common event
$$
 \operatorname{Re}\mathcal L_k(0)\ge g_k I,
 \qquad g_k=d_{R,p}(81C^2)^{-k},\quad d_{R,p}>0 .
$$
For $\lvert m\rvert\le M/\beta$ the negative mass correction costs at most $M/\beta$ in that lower coefficient. If $k\le (1-\eta)\log\beta/\log(81C^2)$ for any fixed $\eta>0$, then $g_k\ge d_{R,p}\beta^{-(1-\eta)}$ and the massive floor is at least $g_k/2$ eventually. The sharper endpoint condition $k\le\log[\beta d_{R,p}/(2M)]/\log(81C^2)$ suffices for each $M>0$. The requested half-log depth relative to $81C^4$ is included. All statements are along the compatible subsequence $3^k\mid N$. They concern positive numerical predictor margins and the actual clamped history. The score's physical Ward signs do not follow from these operator bounds.

## Inverse moments at the same depths

On the good set positive orientation and the raw-source inequalities follow from [the signed clamped argument](negative_mass_clamped_sources.md), now with threshold $g_k$. This gives an untruncated first inverse moment at the negative running mass of at most $2/[g_k(1-N^{-p})]$ under the joint absolute Pfaffian. For nonnegative mass one can control every moment without a $k$-dependent threshold hidden in the angular tail. The [two-endpoint test](endpoint_gauge_at_depth.md) averages $81^{k-1}$ first-level endpoints. A fine tree path from their root to any embedded first-level site has length at most $2\cdot3^k$. First-block averaging incurs error at most $2d$, and the normalized first residuals have joint coefficient at most $1/\sqrt{78}$. Since the normalized higher averages are contractions in the maximum norm, this gives for its color matrix $S_C$
$$
 \|S_Cx_{\rm root}\|\le\frac{H_C}{9(3\sqrt3)^{k-1}}
      +B_C/\sqrt{78}+(2+\sqrt{2\cdot3^k})d .
$$
Here only kinetic edges internal to the final cell are needed. For a singular-value tail partition with fixed final side parameter $A_0$, independent of the large-rectangle choice $A$, one passing test with $\sigma_{\min}(S_C)\ge t$ per rectangle gives joint lower coefficient $c A_0^{-5}243^{-k}t^2$ for an absolute $c>0$. Indeed direct fine propagation across this rectangle adds at most $\sqrt{8A_0 3^k}d$ per point, its maximum fine volume is $(2A_0 3^k)^4$, and Young's inequality controls all other levels as above.

The two Haar rotations apply to the matrix scaled by $81^{k-1}$. Its determinant threshold at $\sigma_{\min}(S_C)<t$ is $81^{3(k-1)}t$, so the quartic polynomial sublevel proof costs $81^{3(k-1)/4}$. The two-variable cap comparison for raw source weights costs at most $K(1+z_1)^{51}$ with constant $K$ independent of $k$; the varying variables use the same twelve second-level auxiliary slots and all later kernel factors are invariant. Repeated pair integration bounds simultaneous failed tests without a separate dependence factor. Thus after putting $t=(s A_0^5 243^k/c)^{1/2}$ the one-cell probability bound is a fixed power of $\beta$ times $s^{1/8}$, uniformly for $k=O(\log\beta)$. Choose $A_0^4/8>r+4$ for the $r$th inverse moment. Integrating up to $N^{-1}$ costs at most $N^{4+r-A_0^4/8}\beta^{O_{R,r}(1)}$, which tends to zero. From $N^{-1}$ to $g_k$ use the separate failure probability $N^{-p}$ with $p>r$. Above $g_k$ the tail integral is at most $g_k^{-r}$. This yields
$$
 \mathbb E_{F_j}\big[\|\mathcal L_k(m)^{-1}\|^r\mid U\big]
 \le g_k^{-r}+o(1),\qquad m\ge0 ,
$$
uniformly over all raw comass orders and fixed fine fields in the stated regime.

[patch]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Patch.lean#L99-L184
[block]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Block.lean#L34-L74
[scalar]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/logarithmic_joint_tail.md
