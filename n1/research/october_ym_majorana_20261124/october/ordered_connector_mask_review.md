# Ordered path comparison for every October predictor

Issues 85 and 149, fundamental $SU(2)$. OpenAI Codex independently checked the [outgoing plaquette calculation](outgoing_plaquette_masks.md) for Li Botao. Input `b788551152ec8cf83ed6ff660dcc308b465129cb`. Its single-connector coefficient $H$ can also be taken to be
$$
 H=\frac{800}{9}(d-1)^2+\frac{9}{4}LJ(L-1),
 \qquad d=2(J+3)L+1.
 \tag{1}
$$
This controls every site and bond tag of positive probability. Compared with the single-edge proof, it charges the whole offset path once.

**Ordered triangles.** For sites $x,y,z$ in one lifted patch, $T(x,y,k)$ denotes transport in coordinate order $k$. Sort the concatenated runs of $T(x,y,k)T(y,z,o)$ into order $o$, preserving the relative order of runs on each axis. The first four runs need at most six exchanges, the second four are already ordered, and there are precisely six cross-block inversions when all axis runs are retained. A given unordered pair of axes accounts for at most one internal exchange and one cross-block exchange. For $T(z,x,o)T(x,y,k)$ sorted to $o$, the same count holds with the internally unordered block second. Zero-length segments cost zero. Finish by combining runs on the same axis, with exact cancellation for opposite signs. Every intermediate vertex is internal: on each axis the unchanged subsequence goes from the first site to the second, then to the third.

Interchanging two runs sweeps one rectangle tiled by at most $(d-1)^2$ distinct elementary faces. Moving the individual steps across each other expresses the relative holonomy as the ordered product of conjugates of those elementary plaquettes or their inverses. Quaternion chord is bi-invariant and subadditive under products. Squaring the sum of rectangle chords costs at most 12. Squaring the elementary chord sum in one rectangle costs at most $(d-1)^2$. A lifted face belongs to at most two of the rectangles, since its plane fixes the two exchanged axes. With $F$ the sum of all internal Wilson plaquette prices and price equal to half the squared chord, each triangle price is at most $24(d-1)^2F$. The [finite enumeration](check_ordered_frame_triangles.py) checks both placements of the unordered block and all pairs of orders on six representative triples. It attains 12 exchanges and two uses of a single face in 6,912 cases.

**Both site frames.** In an axial frame of root $z$ use the second ordered triangle. Center normalization cancels from the chord. For a minimizing frame, the [original one-site stationarity identity (2)](frame_wilson_price.md) gives $\rho_x h_x=\mathbb E_{z,o}h_zT(x,z,o)^{-1}$ and $\rho_x\ge9/10$ at the exhibited cutoff. Transport this equation from $x$ to $y$ by $T(x,y,k)$ and subtract the equation at $y$. The squared norm of the left difference is
$$
 (\rho_x-\rho_y)^2+\rho_x\rho_y|h_xT(x,y,k)-h_y|^2.
$$
Convexity of the squared norm bounds the right difference by the mean of squared chords between $T(x,y,k)T(y,z,o)$ and $T(x,z,o)$. Thus on **both** branches, in the actual selected frame,
$$
 \mathrm{price}\big(h_xT(x,y,k)h_y^{-1}\big)
 \le \tfrac{800}{27}(d-1)^2 F .
$$

**Connector and predictor.** Take the ordered path from offset zero to $u$ and its translate by the length-$L$ coarse bond. Comparing their relative transport to the two straight connectors sweeps at most three transverse rectangles, one per transverse axis. Their planes differ. Each has area at most $LJ(L-1)/2$, and their faces lie in both endpoint patches. The parallel segment cancels exactly. The rectangle price in this comparison is at most $3LJ(L-1)\min(F_x,F_{x+i})/2$. There are also two ordered-path frame errors. Squaring the sum of all three chords costs a factor three. Using $\min(F_x,F_{x+i})\le(F_x+F_{x+i})/2$ proves (1) in $\mathrm{price}(Q_uQ_0^{-1})\le H(F_x+F_{x+i})$. The original roll law has precisely the required offset support. For the minimizing predictor its root mean square distance to the rolled connector is bounded by the same distance for $Q_0$; the triangle inequality then gives $\mathrm{price}(P_eQ_0^{-1})\le4H(F_x+F_{x+i})$. This includes unused tags on the minimizing branch.

**Outgoing mask.** The four link noises, four predictor errors and the center square give nine chord terms for one face. The center square sweeps $L^2$ internal faces. I verified the resulting coefficients $9$, $36H$ and $9L^2$ in the pathwise inequality. Repeated coarse edges have one noise draw per bond, with its price coefficient added for each occurrence. Each coarse site is an endpoint 48 times and each positive edge occurs six times in the full face list, counting multiplicities even on the one-site torus. The resulting moment bound uses the exact one-link Haar tilt for each noise and the [physical signed-to-absolute comparison](arbitrary_plaquette_transfer.md) for the incoming mask at fixed unused stiffness fraction. Conditioning on the compact tags before integrating the central increments is legitimate because the fine cofactor insertion is independent of those increments. A signed mass test at the physical cut still requires its signed marked integral.
