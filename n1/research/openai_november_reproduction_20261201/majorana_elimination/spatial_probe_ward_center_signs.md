# Fundamental center signs for a spatially averaged Ward source

Wilson–Majorana B08.3.3, [Issue 107](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107). Input `cc4e293eb35cad7e539438d32afc10e2fe93e705`. Keep the [November vacuum and mark together](../qcd/MASS_BRIDGE.md). Take the spatially averaged clover source at one temporal origin, the spatially summed sink, and its three disjoint clocks from the [physical Ward measurement](rhmc_ward_continued_fields.md). For the fixed-site source the [earlier comparison](fixed_probe_ward_center_signs.md) already bounds the two sign masses. Here the absolute value is taken **after** the full spatial source sum.

Flip fundamental center signs on the $L=3N^3$ positively oriented spatial links of the source slice. The adjoint Wilson matrix and its Majorana cofactors stay fixed, including in a prescribed Pfaffian-sign sector. Each electric source leaf encounters one such link. Each magnetic source leaf acquires the product of the four signs on its spatial plaquette. All sink leaves stay fixed. The affected gauge action consists of $2L$ temporal faces and $L$ spatial faces. All statements below apply to an undivided one-history current reading or, in either history separately, to the real kernel of any linear combination of the original two-history numerator and denominator.

## Four explicit lifts

Use the three nonzero elements of the additive group of two binary coordinates as colors. Choose a proper coloring $f$ of the cyclic integers modulo $N$ with these colors, so adjacent integers have distinct colors. Such a coloring exists for every $N\ge3$. For a positive spatial link at site $x$ in direction $i=1,2,3$, give it color $f(x_1+\cdots+x_i\bmod N)$. For each of the four group elements $h$ multiply that link by $(-1)^{h\cdot f(x_1+\cdots+x_i)}$, with dot product taken modulo two. Every electric plaquette on the source has a nonzero character. For a spatial $ij$ plaquette with $i<j$ the two direction-$i$ colors cancel. The surviving color is $f(s)+f(s+1)$ for $s=x_1+\cdots+x_j$, and is nonzero.

If color $k$ occurs $n_k$ times on the cyclic integers, it marks $6n_kN^2$ temporal faces. The color of an adjacent pair sum is $k$ precisely when neither endpoint has color $k$. The $n_k$ vertices of color $k$ are incident to $2n_k$ distinct cyclic edges. Thus $3(N-2n_k)N^2$ spatial faces have color $k$. In total every color marks $3N^3$ faces. Each nonidentity lift reverses exactly $6N^3$ plaquettes and changes the action by at most $12N^3$.

The four unweighted readings sum to zero. On a nonzero orbit at least one lift has each sign. The smaller Wilson-weighted sign probability, conditional on a nonzero reading, is therefore at least $1/(1+3e^{12\beta N^3})$. The smaller of the two integrated absolute sign masses is at least $1/(1+e^{12\beta N^3})$ of their total. This applies within each Pfaffian sector and after integration over the exteriors. In particular the [neighborhood lower bound](positive_diagonal_ward_sign.md#both-signs-in-the-unrestricted-gauge-integral) holds for both signs within the **positive Pfaffian sector**. The unweighted sign masses are equal there, both satisfy the pointwise center-averaged Boltzmann lower bound of that proof, and its negative-field ball lies in that sector.

## Least possible maximal number of flipped faces

For a mask on the same sheet, let $k$ be its number of negative spatial links and $j$ its number of reversed spatial plaquettes. Then $K=2k+j$ is its total number of reversed faces. The product of all spatial plaquette signs is one, since each link occurs four times. Thus $K$ is even. For a distribution of masks giving all electric and magnetic leaves the same mean multiplier $-a<0$, one must have
$$
 \mathbb E k=\mathbb E j=L(1+a)/2,\qquad
 \mathbb E K=3L(1+a)/2.
$$
For every $N\ge36$, the least attainable maximum of $K$ is
$$
 K_* = 2\lfloor 3L/4\rfloor+2 .
$$
Necessity follows from evenness and the strict inequality $\mathbb E K>3L/2$.

For attainment, take each of the at most two integers $k=\lfloor K_*/3\rfloor,\lceil K_*/3\rceil$, with even target $j=K_*-2k$. We construct a mask with these exact counts. Translation and coordinate-permutation averages then make its electric multiplier $1-2k/L$ and its magnetic multiplier $1-2j/L$. Mix the two masks with mean $k=K_*/3$. This gives the same mean $j=K_*/3$ and
$$
 a=2K_*/(3L)-1>0
$$
with $K=K_*$ on the entire support.

To start below the target at fixed $k$, partition spatial links by direction $i$ and base coordinate $x_i$. Each of the $3N$ classes contains $N^2$ links. Flipping complete classes changes no magnetic plaquette. Fill complete classes, then fewer than $N^2$ remaining links. The magnetic count is at most $4(N^2-1)$.

To start above the target, take the four-lift construction with two colors alternating on the cycle and a third color at the final vertex for odd $N$. Choose a character killing a color of frequency $\lfloor N/2\rfloor$. Its number of flipped edges is $k_0=3N^2(N-\lfloor N/2\rfloor)$, and its magnetic count is $2L-2k_0$. Correct the edge count to $k$ by $|k_0-k|$ individual flips. The magnetic count is at least $2L-2k_0-4|k_0-k|$.

Reserve four local switches for adjusting the magnetic count. In each take three parallel direction-1 edges with base points $(0,0,z),(0,4,z),(0,5,z)$, for $z=2,8,14,20$. Keep the last edge negative. Initially the middle edge is negative and the first positive. Freeze the other edges of every face incident to the first or middle edges at positive sign. The middle and last edges share exactly one face. The first edge shares none of those four middle faces. Moving the negative sign from the middle to the first therefore increases the magnetic count by two at the same edge count. The four sets of affected faces are disjoint.

At most $128$ edges are prescribed. Impose the initial switches on each of the two starting masks, then restore $k$ using at most $128$ unconstrained edges, which exist with each needed sign since $\min(k,L-k)>256$. This changes the magnetic count by at most $1024$. For $N\ge36$ and $|k-L/2|\le2$, the low count is bounded by $4N^2+1024$ and the high count is at least $L-9N^2-8-1024$. The target $j$ lies between $L/2-4$ and $L/2+4$, strictly between these two bounds.

Join these masks by exchanges of a negative and a positive unconstrained edge. Every exchange changes the magnetic count by at most eight. At the first crossing use the mask attaining the target, if present, or the last mask below it. The shortfall is positive, even and at most eight. Move the requisite signs on at most four reserved switches. The resulting mask has the requested edge and plaquette counts. This completes the construction.

The replay constructs the masks themselves and recounts every resulting face.

| $N$ | $K_*$ | $(k,j)$ |
|---:|---:|---|
| 36 | 209954 | $(69984,69986),(69985,69984)$ |
| 45 | 410064 | $(136688,136688)$ |
| 48 | 497666 | $(165888,165890),(165889,165888)$ |

## Sign weights on the two independent histories

Write $T$ for the preceding average of masks. Then $TF=-aF$ for a real undivided reading $F$ with the other history fixed. Put $R=e^{2\beta K_*}/a$.
Since $a F_+\le T F_-$ and $a F_-\le T F_+$, Haar invariance and the action oscillation $2K_*$ bound either one-history sign mass by $R$ times the other. The one-history bias, the absolute signed integral divided by its absolute integral when the latter is positive, is at most $(R-1)/(R+1)$. In the two-history kernel the signed integral over the first field still obeys the same eigenvalue identity under masks on the second. Applying the bias bound a second time and integrating the first bound for the conditional absolute value gives, for the two sign masses $M_+,M_-$,
$$
 |M_+-M_-|\le\left(\frac{R-1}{R+1}\right)^2(M_++M_-),\qquad
 \min(M_+,M_-)\ge \frac{M_++M_-}{1+(R+R^{-1})/2}.
$$
These inequalities include zero masses by continuity. The signs concern the full marked cofactor at the fixed temporal source. At $\beta=4\log N$ this bounds cancellation on the entire mass cap. The sign of $M_+-M_-$ still requires an exterior estimate.

For independent temporal-origin averages in the two histories, the [full-time construction](full_time_ward_center_signs.md) determines the optimal universal number of flips at every admitted $N\ge39$.

[Exact sheet-count replay](check_spatial_probe_ward_center_signs.py). Li Botao, human operator. OpenAI Codex calculation, with independent internal OpenAI Codex review by transfer_review.
