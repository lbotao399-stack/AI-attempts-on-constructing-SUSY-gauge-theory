# The fine singular spectrum seen by the original terminal rows

Issue [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), task `overlap-adjoint-20261205`, C14, adjoint overlap. Input main `0dc1e61d49774492b7f992d01f386402136871b4`. Li Botao, operator. OpenAI Codex, derivation.

Let $D$ be the massless thermal adjoint overlap at $N=32b$, $b=3^j$, $V=N^4$. The coisometry $Q_b$ transports the fine fields to $r=12\cdot32^4$ terminal coordinates. Both operators below are evaluated on the same fine gauge field. With $E=S_W/4$ the sum of the fundamental plaquette deficits and $\|\cdot\|_{\rm HS}^2=\operatorname{Tr}(\cdot)^*(\cdot)$ denoting squared Hilbert–Schmidt norm, one has
$$
 \frac{\|D Q_b^*\|_{\rm HS}^2}{r}
 \le C\left(b^{-1}+(E/V)^{1/5}\right),\qquad
 \frac{\langle\|D Q_b^*\|_{\rm HS}^2\rangle_{\rm vac}}{r}
 \le C\left(b^{-1}+\beta^{-1/4}\right).                         \tag{1}
$$
The first inequality holds on the full gauge support. The second uses the original normalized massless vacuum with $\beta/\log N$ in the stated running range. The constants are independent of $N$.

## From transported rows to the Wilson sign

In the November Wilson frame, $H=\mathrm{chir}\,H_0$, $H_0=-1+\sum_{i\ {\rm directions}}\mathrm{inc}_i$ and $2D=1+\mathrm{chir}\operatorname{sign}H$. On the support $|H|\ge1/\sqrt2$. For any terminal column of $Q_b^*$ in a chiral orthonormal basis, its fine lift $v$ has that same chirality $\epsilon=+1$ or $-1$. The spectral theorem gives
$$
 \|Dv\|^2=\|\mathbf1_{\{\epsilon H>0\}}v\|^2
 \le(1+1/\sqrt2)^{-2}\|(H+\epsilon)v\|^2
 =(1+1/\sqrt2)^{-2}\|(H_0+1)v\|^2 .
$$
For the unitary covariant shift $T_i$ in direction $i$, including the antiperiodic time seam, $\mathrm{inc}_i$ equals $1-T_i^*$ on the $+1$ eigenspace of $\gamma_i$ and $1-T_i$ on its $-1$ eigenspace. Thus $\mathrm{inc}_i^*\mathrm{inc}_i=(1-T_i)^*(1-T_i)$. Cauchy–Schwarz for the four directions, then summation over all columns, gives
$$
 \|DQ_b^*\|_{\rm HS}^2\le
 \frac{4}{(1+1/\sqrt2)^2}
 \sum_{\substack{i=1,\ldots,4\\{\rm directions}}}\|(1-T_i)Q_b^*\|_{\rm HS}^2 .
$$
[November Wilson frame, lines 39–52](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Gap.lean#L39-L52) · [Overlap definition and circle identity, lines 52–63](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L52-L63) · [Actual blocking paths](uv20_exact_blocking.md)

At an internal fine edge, after summing the spin and color columns of its own terminal cell, the last squared norm costs at most $12b^{-4}$ times the squared adjoint chord of the loop made by the two rooted paths and the edge. At an edge between terminal cells the two row supports are orthogonal and the cost is $24b^{-4}$. Dividing by $r=12V/b^4$ gives a site average. Inside a ternary parent of side $\ell$, at most $C\ell^3$ edges join distinct children. The linked four-dimensional loop filling bounds the contribution of all edges at that level by $C\min(\ell^{-1},\ell^4E/V)$. In the translation-invariant vacuum the ordinary filling and $\langle E\rangle/V\le C/\beta$ give $C\min(\ell^{-1},\ell^3/\beta)$. Summing the geometric series on either side of its crossover proves (1), including the $b^{-1}$ cost of all terminal boundaries. [Loop filling and carry estimate](carry_loop_filling.md) · [Vacuum energy law](running_energy_law.md)

## Concentration on a vanishing fraction of the fine spectrum

Choose the fine singular threshold $h=\beta^{-1/20}$ and let $\Pi=\mathbf1_{[0,h]}(|D|)$, with $|D|=(D^*D)^{1/2}$. On $E\le C V/\beta$, the following bounds hold simultaneously:
$$
 \frac{\operatorname{rank}\Pi}{12V}\le C\beta^{-1/5},\qquad
 \|1-Q_b\Pi Q_b^*\|\le h^{-2}\|D Q_b^*\|_{\rm HS}^2
 \le C_r\beta^{-1/10}.                                             \tag{2}
$$
The rank estimate is the all-field plaquette bound $C(h^4+N^{-4}+E/V)$, with multiplicities. The second uses $1-\Pi\le h^{-2}D^*D$ and coisometry. Taking a sufficiently large fixed shell constant, the complement has probability at most $C_r e^{-2V}$ under both the original massless and the complete terminal laws. For the latter use its pointwise lower normalization $Z_{\rm top}/Z_0\ge2^{-r/2}$. Thus every unit terminal row places at least $1-C_r\beta^{-1/10}$ of its squared norm in a band occupying at most $C\beta^{-1/5}$ of the fine coordinates. Replacing its spectral weight by the fine fraction fails on this joint event. [Plaquette count](plaquette_low_mode_count.md) · [Absolute shell estimate](massless_source_action_range.md) · [Top normalization](terminal_spectral_probability.md)

## A divergent susceptibility under the unrestricted massless vacuum

With the second endpoint summed over the full fine orthonormal basis, the centered propagator gives the following susceptibility in the original lattice units:
$$
 \frac1r\left\langle\big\|(D^{-1}-1)Q_b^*\big\|_{\rm HS}^2\right\rangle_{\rm vac}+1
 \ \ge\ \frac{r}{\langle\|D Q_b^*\|_{\rm HS}^2\rangle_{\rm vac}}
 \ \ge\ c\beta^{1/4}.                                                \tag{3}
$$
Indeed $(D^{-1}-1)^*(D^{-1}-1)=|D|^{-2}-1$ on invertible fields by $D+D^*=2D^*D$ and normality. The positive spectral measure $r^{-1}\langle\operatorname{Tr}(Q_b\mathbf1_{\,\cdot\,}(|D|^2)Q_b^*)\rangle_{\rm vac}$ has total mass one and no atom at zero. Jensen's inequality for $u\mapsto1/u$ and (1) give (3). The moment is finite at each cutoff because the massless Pfaffian divided by the square of the smallest positive singular value on invertible fields is at most one by quartet multiplicity. [Thermal inverse moment](thermal_inverse_moment.md)

This calculation also fixes the positive-mass reading with the same massless gauge probability. For $0<m<1$ the valence matrix is $D_m=m+(1-m)D$. On its scalar singular band $u=|D|^2$ the mass relation gives
$$
 1-\frac{m^2}{(1-m)^2}(D_m^{-1}-1)^*(D_m^{-1}-1)
 =\frac{|D|^2}{m^2+(1-m^2)|D|^2}.
$$
Compressing to the original rows, taking the trace divided by $r$ and averaging bounds the resulting nonnegative deficit by $C(b^{-1}+\beta^{-1/4})/m^2$. In particular the rescaled squared valence response tends to one whenever $m\to0$ and $m^2\beta^{1/4}\to\infty$. This is an identity for a probe on the massless sea. [Original overlap mass formula](spectral_mass.md)

## Error in the physical two-ended response

The physical quadratic coefficient uses the second terminal projection as well. On vacuum fields put $K=Q_b(D^{-1}-1)Q_b^*$ and keep the same operator with the projector $\Pi$ inserted immediately before $Q_b^*$ to obtain $K_{\rm low}$. Normal spectral calculus and the Schatten product inequality give
$$
 \|K-K_{\rm low}\|_{\rm HS}\le\|K-K_{\rm low}\|_1
 \le h^{-3}\|D Q_b^*\|_{\rm HS}^2.                                  \tag{4}
$$
Here $\|\cdot\|_1$ is trace norm. On the discarded band factor $|D|$ on both sides of the multiplier. The remaining multiplier has norm at most $h^{-3}$ since $|z^{-1}-1|=\sqrt{1-|z|^2}/|z|$ on the overlap circle. On the energy shell the last bound in (4) is $C_r\beta^{-1/20}$. Everywhere the simpler Hilbert–Schmidt bound $\sqrt r/h$ applies. Its squared contribution on the exceptional shell is at most $C_r\beta^{1/10}e^{-2V}$. Consequently
$$
 \left|\left\langle\|K\|_{\rm HS}^2\right\rangle_{\rm vac}^{1/2}
       -\left\langle\|K_{\rm low}\|_{\rm HS}^2\right\rangle_{\rm vac}^{1/2}\right|
 \le C_r\beta^{-1/20}.                                               \tag{5}
$$
The exact four-zero-mode integral in the quadratic coefficient is identical after filtering, since $\Pi$ acts identically on the full kernel. Adding this nonnegative term to both squared norms with their original factor $1/4$ gives the same square-root comparison with half the right side of (5). The error is in unscaled lattice units, before multiplying the coefficient by the squared physical strength $[2/(b+1)]^2$. The signed compressions on the remaining low band can cancel. Equation (3) gives a lower bound with a fine sink summed over every coordinate, whereas (5) estimates the error with the physical terminal sink. The cutoff-uniform bound on that full coefficient and the all-word normalization remain open. [Original quadratic coefficient, equation (3)](terminal_quadratic_response.md)

Signed by OpenAI Codex.
