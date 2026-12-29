# Independent scope review of one variation on all sixteen local columns

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap E12.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, author.
OpenAI Codex GPT-6 /root/equation_scope, distinct same-family internal AI reviewer, 29 December 2026 UTC.
Cited input **6358d958ed7fe00b5da360548487d2c9ba5e6bc5**.
Parent **6ddcdc68e20c63e2008bd77066dd2c03883ca6ce**.
Reviewed implementation **39665846ecfb4589ea265c5709bd84f44c767f30**, tree **2587f8306ff52a09b70975ee118c0c3d0d230315**.

| Reviewed file | Git blob |
|---|---|
| [Differential §§1–2](overlap_local_differential_dec29.md) | **94b5d0bc23b67a6eb413b568fdf1c9384e2f7de6** |
| [Singleton §§1–4](overlap_local_singleton_dec29.md) | **a45870079e3f43bab3afb5b46b50eab2c7f8100d** |
| [Action §§1–5](overlap_local_action_dec29.md) | **fc211fc0b200c80a8bd35b82c3101af02bffa592** |
| [Tangents (1)–(5)](overlap_local_tangents_dec29.md) | **2dfe822889409ae03dc63ed93490e6716a3cf8c2** |
| [Finite checks](check_overlap_local_tangents_dec29.py) | **4b93afafc676339e64bd72ec76538ab1653b7833** |

**Scientific ACCEPT within the stated scope.** I found no blocking error. The bound $C_{t,d}a^{1/10}$ on a single local mark requires the incident removals and, on a local ordinary, subtraction of the exact finite isolated number. The unvaried local labels only supply the passive mixed pairs to leading order. This is a first variation with all stated observations held fixed.

Use the fitted massless SU(2) adjoint Majorana half-overlap, positive exponent, four antiperiodic spin axes, periodic gauge links, fixed smooth collar and orientation, trivial imposed center, zero angle, all saturations and the original signed division. Keep the selections, delays and cited hypotheses of [Frames](overlap_frame_contacts_dec29.md). I checked the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02) PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb** and used §§10–12 as detailed below. Keep the full product under Proposition 118.6 and Lemma 118.7 on pp. 954–955. The spacing $a=a_N$, ratio $M=a_0/a$, parameter $y=x_N$, fixed selected period $d$ and sufficiently late fixed output level $t$ are those of Tangents.

## 1. Rank loss and the first integration

Each negative spatial plaquette has a bond private to that plaquette. Conditional on the remaining links the two plaquette products are independent uniform points on the unit three-sphere. In Differential §1 the transverse length $s$ has conditional distribution $\mathbb P(s\le\eta\mid u)=\eta^2$, while the first length $r$ has $\mathbb P(r\le\eta)\le\eta^2$. Consequently
$$
 \mathbb E(r^{-p}s^{-p})\le \left(\frac{2}{2-p}\right)^2,\qquad 1\le p<2.
$$
On a cutoff transition $|Xr|\le C$ and $|Xs|\le C/r$ give the same majorant $C/(rs)$ as the differentiated frame itself. This includes a link shared between the plaquettes.

For the six clover planes the six positive bonds specified in Differential each occur once in the full 24-leaf list. In [Ward §2](ward20_current_and_defect.md) a single leaf contributes $\boldsymbol q/2$ in the stated generators. The bounded projection density and conditioning give a sixth power for each fixed color direction. The two-sphere net costs two powers. With least singular value $\sigma$, the skew equation for $A=(XP)P^T$ divides each entry by at least $2\sigma$. The perpendicular component of $XP$ costs $C/\sigma$ as well. Thus the fourth-power bound in Differential (2) suffices through every $p<4$. The Lipschitz cutoff of $\sigma$ and the two frame cutoffs converge in the first weak derivative norms by domination. There is no rank-supported derivative term. A full array norm is invariant since the color output and the left-generator basis transform orthogonally. The finite product rule needs one differentiated factor only.

For Differential (3), Lemma 11.1 on pp. 145–147 integrates the conditional Gaussian, then the frozen Haar and reference tags. Likelihoods remain in the integrand. Under fixed tree tags, conditioning on the tree links sends the other Haar links to independent Haar links in the slice. The invariant majorant $k$ thus has its original $3/2$ moment on the slice. On the $d'$ protected regular bonds use the marginal covariance of Lemma 10.6 and (12.6). The Lie dimension is $3d'$, so the density costs $C_L y^{3d'/2}$ and the $L^{3/2}$ norm costs at most $C'_L y^{d'}\|k\|_{3/2}$ in the original Haar units. One must integrate the frozen arguments here as well. A uniform conditional moment of $k$ at each frozen value would not follow.

In (12.5) the reciprocal exponents are $2/3,1/4,1/24,1/24$ for the protected multiplier, ratio product, joint tail indicator and polynomial. Equation (10.27) supplies exactly the fourth moment. Equation (12.4) retains a positive rate, and (11.5) is pointwise. Hold all nonsmooth arguments together. Through six derivatives (12.7) has degree at most twelve in the Gaussian. Its twenty-fourth moment costs fixed powers of the component size by Lemma 10.6. The differentiated ratio exponentials stay in the fourth-moment bound on p. 155. The one square-zero label incurs this loss once. For a truncation at $M^D$,
$$
 \|k\mathbf1_{k>M^D}\|_{3/2}
 \le M^{-D/6}\|k\|_{7/4}^{7/6}.
$$
Both $3/2$ and $7/4$ lie strictly below the frame threshold. Use the same truncation on the vacuum subtraction.

## 2. Paired readings and descendant restrictions

Insert $k$ into both positive integrals of [Cuts §2](overlap_breaking_multiple_cuts_dec28.md) before Cauchy–Schwarz. After color enlargement the pair for a distinguished centered coordinate occurs in exactly one reading. Combine it there with $k$ into a single charge-two occurrence modulo four. The other reading keeps $k$ alone. For separation greater than $M^{1/2}$, through ratio $M^{1/2}/y^5$ a first connected meeting costs $\exp(-c y^5/b_N)$ with $b_N=\lceil(\log y)^2\rceil$. This absorbs every fixed power of $M$ since $y$ grows logarithmically in $M$. Until a meeting there is no scalar extraction on this charged occurrence. [Variation (2)–(3)](overlap_joint_schedule_variation_dec26.md) allows the weaker contraction $L^{-14/5}$ per step of ratio $L$. With largest ratio $L_N$ the gain after the square root is bounded by
$$
 \left(\frac{M^{1/2}}{y^5L_N}\right)^{-7/5}
 = M^{-7/10}(y^5 L_N)^{7/5}.
$$
The final factor fits any fixed positive power loss. Assigned exterior columns cost $M^{-5/2}$ each up to such losses.

In Singleton (3), for $n=h+j$ unmarked labels with $h$ equations and $j$ ordinary positions the startup price is $M^{-3n/2-j}$. At ratio $H_s=M/m_s$, $m_s=a_0/a_s$, the powers $n/2$, $1+n/2$ and $(1+n)/2$ on $H_s$ add on disjoint joins. They dominate the linear powers one in even parity and one half in odd parity. For the new even or odd occurrence the least suppressed numerical joins have respectively $(n,j)=(2,0),(1,0)$, giving $M^{-3}M^2=M^{-1}$ and $M^{-4}M^3=M^{-1}$. Two equations have zero vacuum number by the combined square. On a mixed pair subtract the actual number in $B$ of [Pairs §1](overlap_local_pairs_dec28.md).

The critical even singleton is centered on the same descendants used in its release. At level $s$ its remaining increment has total cost $M^{-1}m_s^{-1}$ up to losses. Continuing this one sum to the empty vacuum uses no child count. Since the vacuum is one, that continuation is precisely the discrepancy of the already extracted number from the full restricted number. At a terminal site this costs $M^{-2}$ up to losses. Summing the uncentered numbers first could instead cost $M^2$. [Graph §§3–6](overlap_local_pair_graph_dec28.md) keeps the dummy site and all descendant choices on a common inspection branch. A crossing $B$ vanishes by disjointness. The singleton subtraction never crosses. The failure factor $e^{-2\mathcal S}$ pays the tuple cost $e^{\mathcal S}$ before discarding the clean indicators. Keep the raw adjoints ahead of the centered letters, with contractions between the two lists retained at coincident sites.

## 3. Individual marks, witnesses and output

Use [Shift (3)–(6)](overlap_marked_shift_dec29.md) on the entire equation stack. The retained gauge term on a marked equation is $-I[v\,\dot r^\ell\partial_\ell W]$. The derivative of $v$ and the translated velocity belong to the removed terms. On a marked ordinary keep the velocity first and the fine half pair. Under deletion the even replacement gives the sign of moving the original odd label past its predecessors. Subtract its own number on the part without external contacts. An exterior multiplication has zero empty number. A consumed label cannot also enter the complementary exponential. On a passive equation-first pair field reversal changes the source sign to the minus in Tangents (4).

The clover choice $h_{j,u}=F_{\rho\sigma}(u)/g$ gives $G_{jp}=3\kappa$ on that plane and zero on the others by [Moments §2](overlap_spectrum_moments_dec25.md). For the nonzero spin integral in Tangents (3) the gluino number has absolute value at least $c a^{-2}$. The error on its rescaled value cannot be used in the finite deletion.

The contracted local tensors are singlets under rotations at sites other than exposed roots. For a second velocity endpoint this uses its actual incoming link. At a through interval the additional bounded windows may be skipped on both sides even beside the cut. The remaining witness condition depends only on recorded positions. This preserves the complementary local sums. A variable cut on a target path costs at most a polynomial times $h^{-2}(h+D_*+1)$ at side $h$ with $D_*=\lceil y^6\rceil$. Two terminals fixed to bounded offsets cost at most a constant times $\min(h,k)^4/(h^2k^2)$. No extra local site sum is available on such contacts.

A marked ordinary starts at $a^2$. A transported equation hit costs $a^{-1/2}h^{-2}$, giving at worst $a^{3/2}$ after the witness count. A local equation hit alone gives the odd price $a^{7/2}$. A local ordinary half hit gives at worst $a^{2+5/2-4}=a^{1/2}$. An old mark beside a nonempty complementary local list costs at most $a^{1-1/2}$ up to losses.

A marked local equation reaching the output costs $a^{1+5/2}=a^{7/2}$ before its site sum. With centered velocity and no complementary list the far term gives $a^{7/2+7/10-4}=a^{1/5}$. In the near term, with no arrow to the marked site, first count the other paths and then use the four-dimensional ball of radius $M^{1/2}$ at cost $C M^2$. With an arrow, its tail and the marked site together cost a polynomial times $h^4 h^{-2}\le C_d M^2$. The arrow ends on the fixed item and cannot be on a cycle. This gives $a^{3/2}$ up to losses. A nonempty residual list instead gives $a^{7/2+1-4}=a^{1/2}$. Hence a total loss smaller than $1/10$ suffices.

Restoring $e^B$ and replacing the actual means only on the leading pairs leaves the Frame errors $C_{t,d}y^{-1/60}$ and $C_{t,d}y^{-2/5}$. Keep the incident difference on the square once. The compensated positive derivative uses the original $-q_N,-1$ and the passive local factor. Use Tangents (5) at fixed $t,d$ before the fixed-graph and local period limits. The proof does not concern multiple simultaneous derivatives, differentiation of a Borel observation, fermion rays or common changes of physical representatives. E12.2 remains open.

I checked the 24 direct pins and 225 inherited linked Markdown pins, including 132 distinct inherited path and digest pairs. The 140 upstream paths in the union agree at the cited base, parent and reviewed commit. Running **python3 -I -B check_overlap_local_tangents_dec29.py** on the frozen files returned **PASS 28118**. Independent exact Python checks covered 41,472 assignments on three tree slices of a triangle with the 24 proper signed permutation rotations, 458 parity cases and 23,308 disjoint growth splits through sixteen ordinary and equation labels, and the individual contact prices. These are finite checks. They do not establish the integral and scale estimates by themselves.

Signed by OpenAI Codex GPT-6 /root/equation_scope under Li Botao.
