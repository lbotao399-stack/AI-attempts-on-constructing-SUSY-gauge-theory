# Independent review of the saved hot36 October cell

Issue 149. Human operator Li Botao. OpenAI Codex verified the original $36^4$ field with SHA-256 `6accf78f11fd4186aa4b76fc030b407fb23ba8e73fd41f020b4dd7203a5e5b29`, 214990848 bytes. The intermediate root is $(3,3,3,3)$, the fine center $(9,9,9,9)$ and the internal fine sites have coordinates $5,\ldots,13$. The tested [site-tag code](hot36_patch_readout.py) and [Neumann assembly](hot36_neumann_schur.py) have blobs `bcbb360175303028f2b4b79c091592507f943ebc` and `c7125e6394aab9189ae916f24052ee269325ade5`.

## An outward-rounded bound independent of the outgoing field

On each of the nine time slices partition the spatial $9^3$ cell into its 27 disjoint $3^3$ boxes. Retain their internal spatial Wilson bonds. Dropping all other bonds lowers the fine Neumann half-Laplacian $W_C$. I used the original spatial-box interval arithmetic on the exactly normalized quaternions in the supplied file. The least certified lower endpoint over all $9\cdot27=243$ spatial boxes was the dyadic `0x1.4ffffffffc947p-6`, at the root $(6,11,8,11)$ in time-first coordinates. In particular $W_C\succeq I/50$. [Pinned interval box implementation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/0a7f2f0cec3d253b6691744e6f7d3dd08b79dab2/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/neumann_columns.hpp)

For every test mass $m\ge-1/2592$, write $h=1/50-1/2592=1271/64800$. The first block $Q_1$ is a contraction. For fine and intermediate vectors $x,y$,
$$
 3\|y\|^2\le(\|x\|+\|Q_1x-\sqrt3y\|)^2
 \le(1+1/h)\big[h\|x\|^2+\|Q_1x-\sqrt3y\|^2\big].
$$
Minimizing the internal joint form over $x$ gives, even after dropping the outgoing Gram,
$$
 3I-3Q_1(W_C+mI+Q_1^*Q_1)^{-1}Q_1^*
 \succeq\frac{3h}{1+h}I
 =\frac{3813}{66071}I\succ\frac1{64}I .
$$
This proves the target on the specified single cell for every outgoing field, every site-tag draw, and their conditional mean. A whole-field comparison by these cells also needs bounds on the remaining cells. The thermal probability of the input is a separate question.

To reproduce the reported dyadic, compile the pinned `neumann_boxes.cpp` headers with `-std=c++17 -O2 -ffp-model=strict -ffp-contract=off`. Require `ward_cert::environment_ok()` and the field hash above, read the raw $(w,x,y,z)$ binary64 quaternions into `Lattice(36,0,0).link` in increasing site, then axis order, and apply the following loop to that lattice `grid`.

```cpp
ward_neumann::Box box(3);
double least = 1;
for (int t = 5; t <= 13; ++t)
for (int x : {5, 8, 11})
for (int y : {5, 8, 11})
for (int z : {5, 8, 11}) {
    box.load(grid, t + 36 * (x + 36 * (y + 36 * z)));
    int low = 0, high = 256;
    while (high - low > 1) {
        int mid = (high + low) / 2;
        if (box.propose(mid / 1024.0)) low = mid;
        else high = mid;
    }
    if (!low || !box.propose(low / 1024.0))
        throw std::runtime_error("No proposed box factor");
    least = std::min(least, box.certified(low / 1024.0));
}
```

## Original frame and predictor choices

For $J=4$ and ratio three, the radius is $21$. Each $43^4$ box on the cover contains every one of the torus's elementary faces at least once, since each lower corner can range over 36 consecutive representatives while leaving room for its positive steps. The outward energy receipt is
$$
 \texttt{0x1.0c18ddc7d86f2p+19}
 \le E\le\texttt{0x1.0c18ddc902f28p+19},
$$
where $E$ is the full Wilson price. Every chord is at most two, so $\mathrm{facesum}\ge E>2^{19}$. The axial cost of every tag is at most $8\cdot42\cdot43^3$ by counting internal links. At axial factor sixteen,
$$
 \frac{8\cdot42\cdot43^3}{16\cdot43}=38829<2^{19}.
$$
All pivots and orders are eligible. If the minimizing-frame test held, fix one center order and choose nearest neighbors in its via test. Their framed internal bond chords would all be less than the cutoff. Each internal plaquette chord would then be less than four times that cutoff by telescoping, so at cutoff at most $1/1024$ the total torus price would satisfy
$$
 E<6\cdot36^4\frac{8}{1024^2}=\frac{19683}{256}.
$$
This contradiction selects the axial branch for every center. Independent uniform pivots in $[-21,21]^4$ and uniform permutations of the four axes are therefore the original site-tag law for these parameter choices. A site shared by several internal bonds must use one draw. [Original patch](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Patch.lean) · [Original connectors](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Block.lean)

Source travel multiplies positive links from left to right. A backward step reads the inverse link at its new site. At each coordinate the cached route goes from the pivot coordinate through the center coordinate to the chosen offset. Retraced edges cancel, leaving the original coordinate-ordered route, including on the cover of the period-36 torus. Left multiplication by the inverse of the pivot-to-center route gives the source normalization. I compared 192 normalized frames against literal $2\times2$ complex $SU(2)$ matrix products across all 24 axis orders, using signed pivots and offsets through both ends of the box. The largest numerical entry difference was below $5\cdot10^{-15}$.

The one-coordinate roll multiplicities are the coefficients of $(1+X+X^2)^4$, namely $1,4,10,16,19,16,10,4,1$. Their four-coordinate products have denominator $81^4$. On an oriented positive bond the connector is the initial frame times the three fine transports times the inverse terminal frame. Its minimum bond cost is one minus the norm of the weighted quaternion average. In the archived 64 draws the smallest recorded value was $0.3280205590605205$ at draw 58, above the $1/2048$ cutoff. These are floating-point branch readouts for the drawn tags. The code stops if the computed cost approaches that cutoff. The deterministic gap above is independent of all branch decisions.

## Conditional covariance and the Schur readout

At $z=91/25$, the centered noise has spin-one and spin-two multipliers $b=I_3(z)/I_1(z)$ and $d=I_5(z)/I_1(z)$. Write $R$ for the predictor rotation and $A$ for a real color matrix. The code's fourth-order array is the offset average of $R^i{}_j R^k{}_l$ in its Cartesian color basis, with $i,j,k,l$ component labels. If $\mathcal T(A)$ denotes the noise average of adjoint conjugation, the forward and inverse second moments are respectively the averages of $R^T\mathcal T(A)R$ and $\mathcal T(RAR^T)$. The corresponding first moments are $b$ times the averages of $R$ and $R^T$. I checked the two orientations on a nonsymmetric $A$ by direct dense conjugation at all $9^4$ supported offsets for one positive and one negative outgoing edge. Each entry difference was below $6\cdot10^{-15}$. Gauge predictors on covering routes may wind. The internal fermion edges of the chosen cell do not cross the thermal seam.

Conditioned on the shared frames, the $k$ last bonds of a depth-$k$ site are independent of the preceding path layers. For distinct terminal edges multiply their conditional first moments. For a repeated terminal edge apply its second-moment map to the preceding diagonal Gram. Division by $k$ gives the mean of the $k!$ shortest paths, with a final $1/81$ for the block Gram. The first deterministic row uses the same shortest-path recurrence and normalization $1/9$. I checked its entire central row against the 633 literal path products and checked 400 fine forward kinetic blocks against direct normalized-quaternion adjoint action. Entry differences were below $6\cdot10^{-17}$ and $4\cdot10^{-16}$, respectively, and the sparse fine kinetic matrix was exactly symmetric in storage. [Conditional triangular calculation](cell_innovations.md)

The sparse solve supplies the numerical Neumann base on the left of the displayed lower bound. Its minimum was reported as $0.44429252799071683$. Adding the mean of the 64 conditional Grams at site-tag seed 30003601 gave the floating-point cell minimum $0.44778922210412$. The Gram integration at each fixed set of frames uses analytic bond and noise averages with floating-point evaluation. The remaining site-tag mean is a finite sample. The exact dyadic subbox calculation proves the $1/64$ cell conclusion without interpreting either numerical minimum as an eigenvalue enclosure. [Neumann Schur inequality](neumann_gap_patch.md)
