# Integrating both endpoint slabs at the physical Ward separation

Issue 149, task cliff40-15, Wilson–Majorana B08.3.4. Li Botao, human operator. OpenAI Codex, calculation on `98aa66a`. Fix the original mass $m=1/2592$, time separation $t=N/3$, and $M=\log(1+m)$. Remove from the periodic time circle the disjoint intervals $A=[-l,l]$ and $B=[t-l,t+l]$, with $l\ge3$, $2l+3<t$. Each contains all spatial sites and all four leaves of every marked clover at its end, including the neighboring Ward times. Write $E$ for the two remaining open time intervals. In each of the two independent histories the following integral approximates all six vacuum-divided rows and the projected electric and magnetic selfcorrelations.

## Positive exterior weight

Use $D_{ij}$ for the original antiperiodic Wilson matrix retaining the two temporal faces of $A$ with coefficient $i$ and the two of $B$ with coefficient $j$. All diagonal entries and all other hops retain their original values. At $i,j=0,1$ the matrices split at the deleted faces. Write $G_{ij}=D_{ij}^{-1}$, and $\Delta_A,\Delta_B$ for the hopping matrices restored at the respective pairs of faces. They have norm at most one, since they restrict the complementary-spin temporal shift to the selected directed edges. Each has rank at most $24N^3$ (two faces, two hop directions, six spin-color components per directed link).

For $0\le i,j\le1$, write $D_{ij}=K_m-U_t(i,j)$. The purely spatial block has $\operatorname{Re}K_m\ge(1+m)I$, and $U_t(i,j)$ is a contraction. In its inverse series a term with $k$ temporal hops vanishes between sheet sets at time distance greater than $k$. Thus between any two sets at periodic distance $v$ the block norm is at most
$$
 \sum_{\substack{k\ge v\\{\rm temporal\ hops}}}(1+m)^{-k-1}
 =m^{-1}e^{-Mv}.                                                     \tag{1}
$$
On a disconnected open interval use its internal distance. The [spatial-block expansion](../reviews/positive_endpoint_parity.md) includes the spin seam. Real Majorana symmetry persists under these real face multipliers. Each oriented Pfaffian is positive by deforming the hops to zero with fixed diagonal: the Wilson accretivity floor is at least $m$ throughout.

Write $d=t-2l-2$ for the minimum distance between the supports of the two face matrices. Differentiating the log Pfaffian twice gives
$$
 \partial_i\partial_j\log\operatorname{Pf}(C D_{ij})
 =-\tfrac12\operatorname{Re}\operatorname{Tr}(G_{ij}\Delta_A G_{ij}\Delta_B).
$$
Cyclically compress this trace to the faces. Its two inverse blocks each obey (1) at $d$. Integration over the unit square gives the *pointwise* estimate
$$
 \left|\log\frac{\operatorname{Pf}(C D_{11})\operatorname{Pf}(C D_{00})}
 {\operatorname{Pf}(C D_{10})\operatorname{Pf}(C D_{01})}\right|
 \le 12 N^3m^{-2} e^{-2Md}=:c.                                       \tag{2}
$$
The [single-bond comparison](../reviews/sparse_temporal_conditionals.md) varies physical link values. Here the four complete faces are cut, with a rank cost independent of the slab thickness.

Keep the original Wilson action on every plaquette. Its factors split into $W_E W_A W_B$: assign a plaquette to $A$ or $B$ when it uses any link incident on that core, and the remaining plaquettes to $E$. No plaquette meets both sets. The exterior variables are precisely the links with both endpoints in $E$. Give each core all its incident links, including both temporal faces. Write $\operatorname{Pf}_H$ for the oriented Pfaffian of the ordinary compression to the indicated site set $H$, with the Wilson diagonal retained. Direct-sum factorization, with orientation fixed at zero hopping, gives the following unnormalized replacement density with respect to product probability Haar:
$$
 W_E\,\frac{(W_A\operatorname{Pf}_{A\cup E})(W_B\operatorname{Pf}_{B\cup E})}
                    {\operatorname{Pf}_E}.                           \tag{3}
$$
Indeed the Pfaffian factor in (3) equals $\operatorname{Pf}(C D_{10})\operatorname{Pf}(C D_{01})/\operatorname{Pf}(C D_{00})$. The exact density divided by (3) lies between $e^{-c}$ and $e^c$, on *every* original field. The same bounds hold for the partition ratio. After normalization the density ratio lies between $e^{-2c}$ and $e^{2c}$, also when both laws condition on the same exterior. Under (3) the core variables are independent given that exterior. Its exterior marginal is obtained explicitly by multiplying $W_E/\operatorname{Pf}_E$ by the two separate single-core integrals in parentheses. In particular the exterior is still integrated, with its induced physical weight to the accuracy of (2).

## Propagation through the open exterior intervals

Let $\Pi_A,\Pi_B$ project onto the sites of the two cores. Twice applying the resolvent identity in the indicated order gives
$$
 G_{11}=(I-G_{01}\Delta_B)G_{00}(I-\Delta_A G_{10})
                +G_{01}\Delta_A G_{11}\Delta_B G_{10}.                \tag{4}
$$
Indeed $G_{11}=G_{01}-G_{01}\Delta_A G_{11}$, $G_{11}=G_{10}-G_{11}\Delta_B G_{10}$, and $G_{01}=(I-G_{01}\Delta_B)G_{00}$. After compression from $A$ to $B$ only the term with both face insertions survives in the first product. Its middle block is $G_E$, the inverse of the compression to the two open exterior intervals. Hence the leading operator is
$$
 \Pi_B G_{01}\Delta_B\Pi_E\ G_E\ \Pi_E\Delta_A G_{10}\Pi_A.       \tag{5}
$$
The last term of (4) contains three inverse blocks crossing a distance at least $d$. Its compressed norm is at most $m^{-3} e^{-3Md}$. The left and right factors in (5), contracted with their respective clovers, depend exclusively on their own core and the exterior. At fixed exterior (3) therefore permits integrating them separately before multiplying by $G_E$, in the original noncommuting order.

The two components of $E$ have end-sheet separations $d$ and $N-t-2l-2$. Each contributes only its block connecting its two distinct ends. On the short interval the hop leaving $A$ and the hop entering $B$ are both forward-time hops. The complementary temporal Wilson projector therefore occurs at *both* ends of the intervening block. In the convention of the [charged temporal-shift replay](../reviews/check_temporal_windings.py) this is $(I+\gamma_0)/2$. On the long interval both are backward hops and select $(I-\gamma_0)/2$, with the original seam retained. Omitting the long-interval term costs at most $m^{-3}e^{-M(N-t-2l-2)}$ in operator norm by (1). Its gauge variables remain in (3) and in both one-core integrals.

## Error in the original two-history products

Use spatial translation invariance to average the source on its time sheet and sum the sink. Equivalently both spatial smearings carry $N^{-3/2}$, so their norm product is bounded fieldwise, including the bounded clover leaves, spin traces and the two centered-difference terms. The full row at $t,t\pm1$ is bounded by $C_m e^{-Mt}$. Both-interval (5) is bounded by $2m^{-3} e^{-Md}$. Each row computed with (3) and (5) therefore differs from the exact physical row by at most
$$
 C_m\big[e^{-3Md}+(e^{2c}-1)e^{-Md}\big].                            \tag{6}
$$
For example one may first discard the resolvent remainder in the exact probability law and then change the integration density on the retained term. Keeping only the short interval adds $C_m e^{-M(N-t-2l-2)}$ to (6).

Take $l=o(N)$, including any fixed $l\ge3$, and $g^2=K/\log N$ for fixed $K>0$. The [least physical spin norm](../reviews/positive_endpoint_frequency.md) $\lambda=\min_\sigma\lambda_{\min}G_\sigma(t)$ satisfies $\log\lambda=-Mt+o(N)$. For either original product $P$ or $\widehat\delta$, divide first by the square of its own exact vacuum $Z_N$. Form its approximation from separately normalized rows under (3) in independent histories. Telescoping its two factors and using (6) shows that the upper logarithmic rate, per $N$, of the absolute product error divided by $\lambda^2$ is at most
$$
 -2M/3\quad\text{with both exterior intervals},\qquad
 -M/3\quad\text{with only the short interval in (5)}.                 \tag{7}
$$
In either case the original October kernel with unit terminal observation preserves each integrated row and its two-history product. The signed ordering of the two separately averaged electric and magnetic responses in the remaining exterior integral is open. [Exact charged-block replay](check_two_endpoint_slabs.py) · [Physical spin-order criterion](positive_mass_spin_order.md)

## Conditioning on the published October gauge output

At a specified first coarse field $V$, keep the source's single frame tag $t_x$ at each coarse site $x$. Given those tags the bond-tag sum in the actual October density factors edge by edge. For coarse edge $e$, whose connector uses the frames at its two endpoints, its factor is
$$
 \sum_{\substack{r\in\mathrm{Points}\\{\rm bond\ tags}}}
 \mathrm{predictorMass}(\mathrm{connector},r)\,
 \frac{\mathrm{penaltyWeight}_\beta\big(V_e\,\mathrm{predict}(\mathrm{connector},r)^{-1}\big)}
      {\mathrm{penaltyZ}_\beta}.
$$
Multiply over the edges and by the product of the original site frame masses, then sum over site-tag assignments. This is the finite distributive identity in the [Lean replay](../OctoberSlabTags.lean). The argument retains the minimizing and fallback branches, including their zero weights. [Published kernel](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/Block.lean)

For block side $L$ and averaging order $J$, each site factor uses the fine box of radius $(J+3)L$ around its embedded coarse site. Every route in the objective, the branch tests and the axial prescription stays in that box. On the minimizing branch two inputs identical there have identical objectives with the same unique minimizer. Each connector uses the two site boxes and length-$L$ segments between corresponding points. Its temporal span is contained in the two centers' temporal span expanded by $(J+3)L$ in both directions. [Patch, choices and branch hypotheses](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/Patch.lean)

Choose one coarse time sheet in each exterior interval whose embedded fine time is more than $(J+3)L+2L+2$ from both cores. This is possible for fixed $J,L$ and $l=o(N)$ at all sufficiently large compatible periods. These two sheets divide the coarse time circle into two regions, one containing each fine core. Condition on the frame tags on both sheets. Assign each coarse site and edge to its region, assigning sites and tangential edges on either separating sheet just once. Every vertex variable shared by the regions is now fixed. No factor in either region reads any link incident on the other core: this follows from the temporal spans above, including the adjacent site for a temporal coarse edge. The remaining site tags can consequently be summed separately in the two regions. Thus, at fixed exterior and fixed $V$, the original gauge likelihood is a sum of at most
$$
 (\#\mathrm{FrameTag})^{2(N/L)^3}
$$
nonnegative products of an $A$ factor and a $B$ factor. The separating tags are shared between the two factors in each summand. Multiplying (3) by this exact likelihood gives two independent one-core integrations for each summand of nonzero weight. Normalize only after adding the summands and integrating the exterior. Equivalently, this yields an explicit positive mixture over the exterior and the two sheets of frame tags.

Multiplying by a common nonnegative likelihood preserves the unnormalized ratio bound (2) and the normalized ratio bound $e^{\pm2c}$ at every output of positive density. Thus (6) also holds when coarse observations are fixed, for the spatially averaged experiment. For a fixed point source without restoring translation invariance the sink vector costs at most $N^{3/2}$ more by Cauchy–Schwarz. If only a later coarse output is specified, first retain the complete first output $V$ as an integrated variable. All later October transitions act on it independently of the fine links, so their common likelihood preserves the same absolute error estimates. The least-spin-norm normalization in (7) belongs to the unconditioned physical experiment.
