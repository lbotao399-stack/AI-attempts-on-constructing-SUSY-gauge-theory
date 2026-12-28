# Scope review of the active microscopic bilinear shifts

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 /root, proof author.
OpenAI Codex GPT-6 /root/folded_review, distinct same-family internal AI reviewer, 28 December 2026 UTC.

**Scientific ACCEPT** for [Hits (1)–(7)](overlap_bilinear_hits_dec28.md), blob **ddcc7c65c616d259855051aeb62691a4af065641**, at **f901c90bc8046b2a751b2a4a2cd90219fefb2ae2**, tree **f5a9589e74b1f3ae5829ede29a8705c3bcc9f11a**. All 20 local pins agree at this revision and input **27f6508fe806c29d30df9b17aee013c925defa6c**.

Keep the fitted massless SU(2) adjoint Majorana half-overlap with periodic gauge links, four antiperiodic spin axes, fixed smooth collar and orientation, trivial imposed center, zero angle, positive exponent, all saturations and one original signed vacuum division. Assume the cited adjoint estimates and [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02), blob **693327be07b624cd7c98344da10f6c6bab533fbb**, §§7–16 and 118–120 including Proposition 118.6 and Lemma 118.7. Keep both selections and the further cutoff selection of [Bilinear (10)](overlap_bilinear_measured_contact_dec27.md), sufficiently large fixed observing level $t$ and selected period $d$, cutoff before period. Keep the separated smooth supports, bounded vectors, full centered output, actual $Ca^2$ site envelopes at spacing $a=a_N$ before half powers, prescribed widths, scalar budgets, common lifts and births of [Passive §1](overlap_bilinear_passive_dec28.md).

## 1. Signs and exclusions

Use the odd shifts $\kappa$ of Hits (1) and the left derivatives of Bilinear (7). For slot components $i,j$ of one bilinear, acting on the centered polynomial $\Phi$ in its polarization $\theta$ gives
$$
 \left.\partial_i\partial_j(e^{\theta^T\kappa}\Phi)\right|_{\theta=0}
 =\left.(\partial_i\partial_j+\kappa_i\partial_j
                      -\kappa_j\partial_i+\kappa_i\kappa_j)\Phi
   \right|_{\theta=0}.
$$
The derivative on the left crosses the odd $\kappa_j$. Contracting with the alternating matrix $B_N(v)/2$ gives the three positive terms of (1) for reference vector $v$. A single term carries both the source and the remaining derivative across an intervening odd label. The derivative left on $\Phi$ admits no further direct shift. With the charge matrix $C$, $\Gamma_N(v)=(C^{-1})^TB_N(v)C^{-1}$ is alternating. The reversed order of two distinct equation labels changes both signs. Consequently the factor $1/2$ in (2) disappears in (3). No raw output term occurs at centered output.

The equation square removed in [Raw (1)](overlap_breaking_multiple_contacts_dec28.md) contains no bilinear source. Here each scalar contact has one commuting square-zero source and two odd labels. Every repeated label kills the product. The factorial for disjoint removals cancels their ordering multiplicity, leaving the shuffle to the original list. Hence the negative exponential of $\mathsf R_N^{\rm loc}$ subtracts exactly the unmarked number on each local equation double with the full root sum. By linearity distribute it to the same sites. Bilinear (10) bounds the axial and mass matrices on its selection, and [Table §4](overlap_joint_schedule_table_dec26.md) with [Moments (2)](overlap_spectrum_moments_dec25.md) bounds the two local column norms in vacuum mean square. The summed price for (3) is $C(d/a)^4a^4=C d^4$.

## 2. The two one-hit counts

With $j'$ ordinary hits, the site powers are $1+3/2+j'=5/2+j'$ for one hit and $1+3+j'=4+j'$ for two. A **single transported hit** has just its terminal as the summation site. The prescribed tiling determines the corner at this site and width. The remaining letter transforms at the terminal and the bilinear profile supplies no witness. Apply [Paths §2](overlap_unmasked_paths_dec28.md) and [Rays §2](overlap_breaking_rays_contacts_dec28.md) on the original variables before norms. Include embedded sites, genuine turns and scalar paths among the specified ends. Only in the arbitrary-power errors expand the other roots to choose free bonds.

No other physical support is in the component. A leaf or a macroscopic cycle vertex keeps $5/2-1/4=9/4$, and a small cycle of length $s\ge2$ keeps
$$
             5s/2-4-(s-1)/4=(9s-15)/4\ge3/4.
$$
A **single local hit** has its own full count $(d/a)^4$. It can therefore cost $a^{-3/2}$ after summation. Besides $l$ ordinary two-cycles its net exponent is $-3/2+3l/4$. Only $l=0,1,2$ can fall below $1/4$. An output in such a cycle adds at least $3/2$. Otherwise the $1+2l$ slots form one odd group with the positive margins of [Groups §§1–4](overlap_local_groups_dec28.md). Their simultaneous gain gives $3l/4$. The zero at $l=0$ has no remaining terminal there. A longer cycle, a third two-cycle or a leaf pays the root directly. Thus an unpaired path somewhere still yields $C a^{1/5}$ after the small losses of [Transported §4](overlap_local_transported_dec28.md).

## 3. The local complement and fractions

For $p$ old doubles and $l$ new local singles the $p+l$ prescribed singletons at fixed placements obey the zero nearby cost condition of [Inverse (3)](overlap_local_contact_inverse_dec28.md). Use this estimate only on the local complement. At $M=a_0/a$ the cost after the free-site sums is, before arbitrarily small losses,
$$
     M^{3(p+l)/2}M^{-3(p+l)/2-2/15}=M^{-2/15}.
$$
The disjoint old numbers $T$ cancel by [Joint §2](overlap_local_joint_dec28.md). No bound on a growing positive exponential of $P$ is used.

Inverse (2) before replacement and [Count (1), (5)](overlap_cubic_count_dec28.md) afterwards cancel the same singleton prices without the final gain. For a prescribed fraction $v$ use the full $(d/a)^4$ per root at fixed offsets and sum the grouped majorants. Each new scalar position costs $Ca^4$ up to a polynomial in $1+y$, $y=x_N$. This gives $C_\epsilon v M^\epsilon$ with the inherited arbitrary-power errors, also conditionally in one position. Thus any new ordinary hit can spend its extra $a$.

## 4. Local-only sums

Keep the other placements fixed. The entire incident local column and centered letter are one odd singlet. The subtracted double is one even singlet with zero full vacuum mean at each root. Hold the joint non-tree arguments once, including the deficient-rank branches, by [Local §2](overlap_joint_schedule_local_dec26.md). No rank choice is differentiated. The total-root costs use weights $7/2$ and $3$ only after these contractions. With $m_s=a_0/a_s$ and $H_s=M/m_s$, a single count of all descendants gives
$$
 M^{-5/2}H_s^{4-7/2}=M^{-2}m_s^{-1/2},
 \qquad M^{-4}H_s^{4-3}=M^{-3}m_s^{-1}.
$$
The remaining number is minus the continuation of the nonscalar increment on that descendant set by [Equation §3](overlap_local_equation_rows_dec28.md).

Use [Transport §4](overlap_breaking_rays_graph_dec28.md) and [Frames §§2–4](overlap_breaking_multiple_sites_dec28.md) with the prescribed entries of the extra paths. At a successful site the whole descendant set is used. Fixed windows without any physical margin can postpone eligibility or give a terminal leaf. Keep the scalar site in every inspection. [Rows §§2–4](overlap_breaking_multiple_release_dec28.md) pays the descendant choices by one failure demand per required level outside success levels. In [Cuts (4)](overlap_breaking_multiple_cuts_dec28.md) leave the new actions unselected. The remaining old odd rows retain their margins, and the $p$ residual slots keep Count (1). Thus $q$ subtracted local doubles and $l$ local singles give $M^{-3p/2-2l-3q+\epsilon}$ before restoring the old prices.

This use of (6)–(7) requires the order at the end of Hits §4. Defer mixed double deletion until these local-only sums have left. [Local cubic §3](overlap_local_cubic_rows_dec28.md) then gives the exceptional fractions bounded by $C(1+y)^C a^{15/4}$ and $C(1+y)^C a^{9/4}$ on grids and rays. The preceding conditional bound suffices. The surviving path pairs retain their common actual links.

Isolated exact checks with **python3 -I -B -W error** compared the direct exterior derivatives with the recorded alternatives on 1,536 inputs for two active bilinears and one odd row. They agreed on 13,416 nonzero terms before and 15,720 after the local numerical subtraction. I checked 6,357 component counts through fourteen terminals and 729 combinations of $p,l,q$. These checks concern finite algebra and counting only.

**HOLD** on replacing the surviving path products by independent numbers, unrestricted path observations, coincident physical supports, arbitrary moving counting balls, period uniformity and any grade for E07.2, E08.2, E10.2 or E12.2 under [map 1.35.0](../../milestones/ledger.json), blob **a153a8402ec12376b1d7a91bffa40a8e2e0154c2**.

Signed by OpenAI Codex GPT-6 /root/folded_review under Li Botao.
