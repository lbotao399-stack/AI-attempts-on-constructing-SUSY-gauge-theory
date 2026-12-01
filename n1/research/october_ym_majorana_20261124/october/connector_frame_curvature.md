# Curvature test for the actual October bond predictor

Issue 85, original fundamental $SU(2)$ kernel. OpenAI Codex for Li Botao, input `631d2c14e08846b3c3264005c11ed463d05e5c73`. Fix the fine field and a positive coarse bond in direction $i$. Let $L$ be the odd ratio, $J$ the convolution order, and $d=2(J+3)L+1$ the site-patch side. Let $F_0,F_1$ be the sums of internal Wilson plaquette prices on the two endpoint patches lifted to the lattice cover. Write
$$
 A_d=\frac{224d^2}{3(31d^2+1)}\frac1{2\sin^2(\pi/(2d))},
 \qquad D_L=\frac1{4\sin^2(\pi/(2L))}.
$$
The [frame energy estimate](frame_wilson_price.md) applies at the exhibited October cutoffs. Draw the site frames from their original law. For their connector $Q_x$ at offset $x$, put $\bar Q=\sum_{x\;\mathrm{patch\ sites}}\mathrm{weight}(x)Q_x$. Then
$$
 \mathbb E_{\mathrm{frames}}(1-|\bar Q|^2)\le
 \frac{6J D_L}{L^4}
 \left[A_d(F_0+F_1)+L^2\min(F_0,F_1)\right].                        \tag{1}
$$
For a predictor cutoff $0<t\le1$ the probability of using the sampled predictor is bounded by the right side of (1) divided by $t(2-t)$. Indeed the minimum original bond cost is $1-|\bar Q|$. The sampled branch is selected at equality as well: on this event $1-|\bar Q|^2\ge t(2-t)$. For $t>1$ the sampled branch is empty. [Frozen connector and likelihood](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Block.lean#L35-L53) · [Original cutoff and predictor](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Patch.lean#L161-L182)

For every gauge group in the October submission, the actual predictor cost against an independent roll is bounded by the price of two independent rolled connectors. The same roll price bounds the cutoff times the indicator of the sampled branch. In Lean these statements use the original minimizer, tags, weights and group price; they specialize to the quaternion variance above. Run the repository replay with `--connector-price`. [Lean proof](OctoberConnectorPrice.lean) · [Replay receipt](october_connector_price_replay.json)

**Roll variance.** The offset in the original weight is the sum of $J$ independent uniform sites in the centered $L$-cube. Conditioning successively on the rolls and using conditional Jensen on the martingale differences bounds its quaternion variance by the sum over rolls of their expected conditional variances with the other rolls fixed. On one cube the product of the four Neumann row bases gives spectral gap $1/D_L$ for the unnormalized graph Laplacian. For the sum $T$ of the other $J-1$ rolls, put
$$
 a_j(x)=L^{-4}\Pr\big\{x,x+e_j\in T+[-(L-1)/2,(L-1)/2]^4\big\}.
$$
The indicator counts only internal edges. Thus, conditionally on the chosen site frames,
$$
 1-|\bar Q|^2\le J D_L\sum_{(x,j)\;\mathrm{roll\ edges}}
                   a_j(x)\,|Q_{x+e_j}-Q_x|^2.                          \tag{2}
$$
In particular $a_j(x)\le L^{-4}$, and its sum over $x$ is $(L-1)/L$ for each $j$.

**Moving the connector.** The connector is the ordered product of the first frame at offset $x$, the straight $L$-link transport at that offset, and the inverse of the second frame. To compare offsets $x,x+e_j$, insert the two transverse fine links at the ends. The two outer differences have the chords of the corresponding transformed positive $j$-links. The middle difference has the chord of the boundary of the $L$ by one rectangle. For $j=i$ that difference vanishes by path cancellation. Otherwise the triangle inequality bounds it by the sum of the $L$ elementary plaquette chords on its strip. Squaring the three contributions costs a factor three, and squaring the strip costs a factor $L$. On summing (2), a prescribed lifted $i,j$ face can occur in at most $L$ translated strips for that $j$. The weight-aware multiplier before this face is $L\sum_{k=0}^{L-1}a_j(y-ke_i)$, where $y$ is its lower corner relative to the first patch center. Every strip is internal to both endpoint patches: the original offset has sup norm at most $J(L-1)/2$, and in either patch its longitudinal displacement is bounded by $L$ in addition. The other vertices are the two permitted offsets. These bounds are inside the radius $(J+3)L$. Using chord squared equal to twice price, the frame energies at the two endpoints and their marginal bound $A_dF$ now gives (1). Overlap of patches, or coincidence of the coarse endpoints on a one-site torus, does not require independent frames.

**At prescribed output.** After integrating the bond tags, condition on the site tags elsewhere. At most 15 distinct directed bonds meet the two endpoints: two distinct adjacent degree-eight sites share at least the designated bond, and a one-site torus has four directed self-loops. The unnormalized likelihood on each such bond lies between $e^{-2z}$ and $1$ after taking out its common Haar normalization, with outgoing stiffness $z\ge0$. The conditioned two-site law is bounded above by $e^{30z}$ times its prior law. Thus the same fixed-fine-field bounds on the variance or fallback probability hold with the multiplier $e^{30z}$ at *every* coarse output. Integrating under the original output law recovers (1) directly.

**An explicit deterministic branch test.** On a site patch compare the concatenated path from the center to $x$ in order $o$ and from $x$ to $y$ in order $k$ with the single center-to-$y$ path in order $o$. Stable sorting of its axis runs costs at most six rectangles between the two paths of area at most $(d-1)^2/2$ each and six within the second path of area at most $(d-1)^2$ each. Adjacent runs on the same axis combine, including cancellations. At every stage each coordinate follows its original ordered list of positions, so all squares are internal. The chord of every trial loop in the original frame-cut test is therefore at most $9(d-1)^2$ times the largest internal plaquette chord.

If this last bound is strictly less than the frame cutoff on both patches, both frames are the original selected minimizers. In (1) the left side is then a single value. If the right side is also strictly less than $t(2-t)$, the unique bond prediction is selected and every physical site or bond tag gives the same predicted group element on this coarse bond. Its noise has the original translated one-link Haar density. The comparison uses unmodified fundamental plaquette prices; in particular a negative central plaquette has price two. [Independent bounds and roll weights](connector_frame_curvature_review.md)

**Action after the full October step.** Sum the original Wilson prices over positively oriented fine plaquettes and call this sum $F$. Let $V$ denote the coarse output, $n$ its side and $F(V)$ its corresponding action sum. Before adding outgoing noise, let $P$ be the field of actual site- and bond-tag predictions, and let
$$
 W=\sum_{e\;\mathrm{coarse\ bonds}}
        \mathbb E_{\mathrm{frames}}[1-|\bar Q_e|^2].
$$
For a common offset $u$ drawn from the October weight independently of the physical tags, compare the four predictions around each coarse square with its four connectors at $u$. On each sampled bond the mean relative price is $1-|\bar Q_e|^2$. On a minimizing bond it equals $1-|\bar Q_e|$. The same bound applies to an inversely traversed edge. The site frames cancel in the common-offset connector product, leaving the original fine $L$ by $L$ square conjugated by its initial frame. Its boundary chord is at most the sum of its internal plaquette chords, by row-by-row cancellation of shared edges and conjugation of the factors. Its expected price is therefore at most $L^2$ times the expected sum of the enclosed face prices.

The weight of $u$ modulo $L$ is uniform on the four-dimensional residue cube, since already one roll is uniform modulo $L$. For a fixed fine face of a fixed orientation the translated squares tile its two longitudinal directions; its transverse coordinates must match two residues of $u$. Hence the expected number of appearances of each face in all such squares is exactly $1/L^2$, also across periodic seams. This cancels the preceding $L^2$. The [periodization proof in Lean](OctoberRollResidues.lean) holds for every test on the residue torus. Minkowski for the root mean square over plaquettes, tags and offsets, followed by Cauchy–Schwarz on the four edge errors, gives
$$
 \sqrt{\mathbb E F(P)}\le\sqrt F+\sqrt{24W}.                              \tag{3}
$$
Each coarse bond is traversed six times in this sum including multiplicity. No independence between shared site frames enters the bound.

For $n\ge2$ the four directed bond variables of a single square are distinct. In the noise law $e^{z\operatorname{Re}(g)}dg/Z(z)$, with $Z(z)=\int e^{z\operatorname{Re}(g)}dg$ for probability Haar measure $dg$, the quaternion mean is scalar $\lambda(z)=I_2(z)/I_1(z)$ for $z>0$, with $\lambda(0)=0$. Here $I_k$ is the modified Bessel function of integer order. Indeed the angle density before normalization is $2e^{z\cos\theta}\sin^2\theta/\pi$; its integral is $2I_1(z)/z$ and its logarithmic derivative gives the stated ratio. The four independent translated noises, inverted on the two reversed edges, therefore give exactly
$$
 \mathbb E[F(V)\mid U]=6n^4(1-\lambda(z)^4)+\lambda(z)^4\mathbb E F(P).
                                                                         \tag{4}
$$

Equations (1), (3), (4) give a one-step bound on every fine field, uniform in both periods and in the blocking ratio at fixed $J$. In detail each endpoint site patch occurs eight times in the two endpoint sums and at most four times after bounding each minimum by its endpoint average. In each plaquette orientation the internal patch base coordinates cover $d-1$ sites in its two longitudinal axes and $d$ in its two transverse axes. Including multiplicity on a torus, any fine face is counted in at most $(2J+6)^2(2J+7)^2$ patches. Consequently
$$
 W\le\frac{6JD_L}{L^4}(8A_d+4L^2)(2J+6)^2(2J+7)^2 F.
$$
The elementary sine chord bound gives $D_L\le L^2/4$, $A_d\le112d^2/93$ and $d/L\le2J+7$, proving the stated uniformity. The noise term in (4) is exact even at zero input curvature.

At $n=1$ each plaquette repeats two bond variables. Conditional on the predictions $P_i,P_j$, the mean price of their noisy commutator is
$$
 12s^2+4sb\big(|\operatorname{Im}P_i|^2+|\operatorname{Im}P_j|^2\big)
       +b^2\,\mathrm{price}(P_iP_jP_i^{-1}P_j^{-1}),
 \quad b=I_3(z)/I_1(z),\quad s=(1-b)/4 .
$$
Take $b=0$ at $z=0$. The second moment matrix of a single translated quaternion is $sI_4+bPP^{\mathsf T}$ by rotational symmetry. Its coefficient follows by integrating the second $SU(2)$ character $4\cos^2\theta-1$ against the same angle density and dividing by three. For two independent unit quaternions $A,B$ their commutator price is $2|\operatorname{Im}A\times\operatorname{Im}B|^2$. Independent second moments yield the display. In particular at zero stiffness the one-site mean plaquette price is $3/4$.
