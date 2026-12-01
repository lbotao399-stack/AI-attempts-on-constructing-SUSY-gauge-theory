# A fixed local commutator domain for the original compact scalar

OpenAI Codex, Wilson agent. Human operator Li Botao, 24 November 2026. Put $c=\alpha/722$ and retain the Fourier coefficient bound $(M_K+c)e^{-\sigma_+(|y|_1+|z|_1)}$ on the two square-root factors, and the exact difference of the two path transports in [the compact reference (17)](../../stage40_20261124/reference/positive_compact_reference.md). Let $l=|y|_1+|z|_1$. Choose an integer $R\ge1$ and a real $s>0$, independently of depth, volume and coupling, so that

$$
 (M_K+c)\sum_{y,z:\ l>R}e^{-\sigma_+l}\le c/8,
 \qquad 9\,2^{-7/4}(M_K+c)\sqrt{s}\sum_{y,z:\ l\le R} l^2e^{-\sigma_+l}\le c/8. \tag{1}
$$

The sums are over the original infinite-lattice displacements in four dimensions. Exponential summability and finiteness of the second sum ensure such choices exist.

In each term of (17), use $P_0=P_{x,z-y}$ for the direct transport to the base, $P_1=P_{x,-y}P_{x-y,z}$ for the two successive transports, and $Y=P_0 f_{x+z-y,\mu\nu}P_0^{-1}$. Fill $P_1P_0^{-1}=B_1\cdots B_m$ by sorting adjacent different-coordinate steps and canceling adjacent inverses on the cover as in that theorem. Each $B_i$ is an actual elementary plaquette of either orientation conjugated by an actual connection path to $x$, and $m\le4l^2$. Set $F_i=-i(B_i-B_i^{-1})$. Impose only the following local, gauge-invariant condition on the real configuration:

$$
          \|[F_i,Y]\|_{\rm HS}\le s
          \quad\text{for every term with } l\le R\text{ and every filling occurrence }i . \tag{2}
$$

Then the original ordered-path action, at every depth and with its quartic term exactly as specified, satisfies

$$
                        S_j(U)\ge (c/2)S_W(U). \tag{3}
$$

For the proof write $h_p=\|I-\operatorname{Ad}U_p\|_{\rm op}=2|\sin\theta_p|$, where $e^{\pm i\theta_p}$ are the fundamental eigenvalues. Thus $\|f_p\|_{\rm op}=h_p$, $\|f_p\|_{\rm HS}=\sqrt2h_p$, and $h_p^2\le2S_{W,p}$. Abbreviate the initial and final plaquette indices of the trace by $p,q$. For long terms unitarity bounds the absolute trace difference, including its $1/4$, by $h_ph_q$. Its sum over translates and equal orientations is at most $\sum_p h_p^2$. For short terms telescope the product $\operatorname{Ad}_{B_1}\cdots\operatorname{Ad}_{B_m}-I$ with prefixes on the left and the unchanged $Y$ on the right of each difference. The exact decomposition $B_i=(\operatorname{Tr}B_i/2)I+iF_i/2$ gives

$$
 \|(\operatorname{Ad}_{B_i}-I)Y\|_{\rm HS}
 =\tfrac12\|[F_i,Y]\|_{\rm HS}
 \le\tfrac12\min\{s,2\sqrt2h_{r_i}h_q\}, \tag{4}
$$

where $r_i$ is the filling plaquette before transport. The resulting absolute trace cost of one short occurrence is at most

$$
 \frac{\sqrt2h_p}{8}\sqrt{2\sqrt2s h_{r_i}h_q}
 \le 2^{-7/4}\sqrt{s}\left(\tfrac12 h_p^2+\tfrac14h_q^2+\tfrac14h_{r_i}^2\right). \tag{5}
$$

For each fixed pair of paths the two endpoint terms have at most one translate charge each for every filling position. A given filling plaquette has at most six orientation charges at that position when summing the six endpoint orientations. Charging $m\le4l^2$ occurrences bounds the short cost by $9\,2^{-7/4}\sqrt{s}l^2\sum_p h_p^2$ before its square-root coefficient. This includes plaquettes whose distinct cover occurrences agree on a finite torus. Adding both sides of (1) bounds $|S_j^+-S_j|$ by $(c/4)\sum_p h_p^2\le(c/2)S_W$. The known $S_j^+\ge cS_W$ proves (3).

## Locally reducible rough fields

The condition applies on an open neighborhood of locally commuting transported plaquette curvatures, uniformly in $g$. For example, in a ball of radius $2R+4$ about each base, suppose there are site frames and comparison links in the normalizer of a maximal torus of $SU(2)$, whose projection on its two-element Weyl group has trivial elementary plaquettes. The torus, frames and comparison field may differ from ball to ball. Each comparison plaquette is torus-valued and every comparison transport preserves its real Cartan line, possibly reversing its orientation. Thus $[\widehat F_i,\widehat Y]=0$ on that ball. Nontrivial Weyl holonomy about a periodic cycle is allowed. On such a comparison field everywhere, all long terms also agree if there is a global parallel Cartan line with flat Weyl connection on the cover; the two-path discrepancy is a product of transported torus plaquettes and fixes $Y$.

For a nearby real field, assume each fundamental link in the framed ball is within operator chord $u$ of its comparison value. The sorting word has length at most $2l$ throughout, and each filling conjugating path can be taken to have length at most $2l+2$ (a local rotation to the declared fundamental plaquette corner costs at most two steps). The direct path has length at most $l$. The original plaquette curvature variation costs at most $8u$ in operator norm. Conjugation along $a$ steps contributes at most $4au$, by unitary telescoping and $\|f\|_{\rm op}\le2$. Hence

$$
 \|[F_i,Y]\|_{\rm HS}\le4\sqrt2\,[16+4(3R+2)]u . \tag{6}
$$

Taking $u\le s/[4\sqrt2(24+12R)]$ enforces (2) on the whole lattice. This fixed tube permits noncommuting perturbations and maximal elementary adjoint curvature. Neither the tube width nor (3) contains the number of nonzero plaquettes. The collar filling inequality now gives a uniform scalar cost on the entire fixed domain, including its physical $S_j^+-S_j$ compensator. It is an unshifted estimate; curved relative action and integration on the remaining rough field domain require further input.
