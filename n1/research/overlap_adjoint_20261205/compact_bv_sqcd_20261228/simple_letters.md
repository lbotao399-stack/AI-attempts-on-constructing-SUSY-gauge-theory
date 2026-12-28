# The full microscopic gluino polynomial at logarithmic coupling

The pressure estimate by itself cannot exclude a large low-mode contribution to a word with its Pfaffian removed. Here we use the increasing-order estimates as well. The first result is an estimate of **absolute variation** against arbitrary tests of the gauge history. This includes the part carried by zero-vacuum configurations. The limiting fermion computation on microscopic sites is a Wick calculation with the free *lattice* symbol, with its actual contact. The control is uniform over the choices of a fixed number of sites.

## 1. Statement

Take one massless adjoint Majorana, $G$ compact, simply connected and simple, the fitted history and choices of [Start](simple_start.md), [Flow](simple_flow.md), [Vacuum](simple_vacuum.md) and [Columns](simple_columns.md). Use the notation of these notes and their inputs at the pinned revision in Start. Use the following proof estimates as well, with the corrections in the last row.

| Name | Input |
|---|---|
| Raw | [Raw words and a distinguished occurrence](../overlap_order_marks_dec26.md), [common linear estimate (2)](../overlap_schedule_columns_dec26.md), [joint growth (7)](../overlap_schedule_products_dec26.md) |
| Bands | [Spin history sections 1–3](../overlap_schedule_bands_dec26.md), [flat ends](../overlap_order_kernels_dec26.md), [finite and cover comparisons](../overlap_current_phase_dec25.md) |
| Window | [Replacement on good sets](../overlap_current_comparison_window_dec26.md), [forms, flat step and composition (16)–(23)](../overlap_schedule_short_distance_dec26.md) |
| Corrections | [Supplement sections 1–3](../overlap_schedule_short_distance_review_supplement_dec26.md) on degree, sign and recovery of the retained part |

We take an infinite list of depths $N$ whose last
$$
  K=K_N=\lceil(1+\log\log x_N)^5\rceil
$$
steps are in a single plateau with no slot weight change. This is available before applying Vacuum by choosing the depths in the interior of the plateaus, whose final $x$ is at least the cube of the initial one and whose increments are $B_g\log L(j)$ at index $j$. The extra ratio and delay requirements here can be imposed for all the finite lists through order $j$, as in Columns. All results below are **conditional** on the cited integration estimates, including the November inputs. We do not require a second fixed-ratio construction, or a nonzero renormalized current. At each fixed selected period $D_{\rm box}=3^i$ take $N\to\infty$ along the selected subsequence. One may use the resulting estimates in a diagonal with increasing periods by delaying its depths. Constants in the following estimates can depend on $D_{\rm box}$.

Set
$$
 u=1+\log\log x_N,\quad P=\exp(u^3),\quad
 \epsilon_N=\exp(-u^4),\quad b=b_N=\lceil(\log x_N)^2\rceil,\quad
                    H_N=\lfloor b/u\rfloor .                       \tag{1}
$$
Here $N$ indexes the steps, the side in lattice units is $n_N=D_{\rm box}/a_N$, and the basic Wilson coefficient is $\beta_{\rm bare}\asymp x_N\asymp\log n_N$. Take $k$ distinct sites $E$ on this torus, $k$ fixed, with all their slots. For a set of coincident sites take the union once. Use the vector $\phi[E]$ and norm of [Local mass](local_mass_norm.md). Let $p=\phi_\varnothing$ and $d\nu_N=d\mu_N/\mathcal Z_N$ with the physical gauge weight, its probability extensions and the full vacuum denominator, so $\int p\,d\nu_N=1$.

Join two sites of $E$ when their lattice distance is at most $H_N$. In each component transport all color indices to one member on a tree of paths of total length at most $C_k H_N$. Shortest paths along a spanning tree of the component suffice. Use the actual spin cuts in lifting the slots to the cover. One can move each seam to an empty coordinate gap of length at least $n_N/k$ by a sign change on the slots, choosing a middle third of the gap. The paths stay away from that seam. In this convention write $v_E$ for the transported vector, allowing for the spin signs. These are unitary changes, preserving the mass readings used in Local mass.

Let $v_E^0$ be the tensor product of normalized centered **source-order** free half-overlap Wick vectors on the lifted components, with the Koszul signs for putting all slots in the original order. Each component has its own color frame and no contractions to the others. At $p'\ne0$ in the Brillouin zone, use
$$
 \begin{split}
         k_0&=\sum_\mu(1-\cos p'_\mu)-1,\quad
         \omega=\sqrt{k_0^2+\textstyle\sum_\mu\sin^2p'_\mu},\\
         D_0&=\tfrac12(1+(k_0+i\gamma\cdot\sin p')/\omega),\\
         K_0(p')&=(D_0^{-1}-1)C^{-1}
              =-\frac{i\gamma\cdot\sin p'}{\omega+k_0}C^{-1}.
 \end{split}                                                       \tag{2}
$$
The kernel is tensored with the color identity, with Fourier convention of [the mass reading](simple_ward.md). Its singularity $O(|p'|^{-1})$ is locally integrable. Its position kernel is bounded by $C(1+|z|)^{-3}$, by a dyadic partition at zero and four integrations by parts on each annulus. The off-origin monomials in a Wick vector are Pfaffians of the corresponding skew submatrices. The coefficient of the empty set is one.

**Conditional theorem.** Uniformly over the selected sites and paths of the indicated lengths,
$$
      \int\|v_E-p\,v_E^0\|_2\,d\nu_N
                   \le C_{D_{\rm box},k}
                          \big(\sqrt{\epsilon_N}+H_N^{-3}\big).     \tag{3}
$$
For one component omit the $H_N^{-3}$ term. In particular
$$
      \int\|\phi[E]\|_2\,d\nu_N\le C_{D_{\rm box},k},\qquad
      \int_{\{p=0\}}\|\phi[E]\|_2\,d\nu_N\longrightarrow0.           \tag{4}
$$
The error in the first formula is in variation on the **entire** gauge history. The result covers arbitrary bounded Borel coefficients there and in any site frames by carrying back the comparison as well. The path choices in the calculation are fixed geometric paths. No smoothness of a test multiplying the final vector is required. The local contact factor gives the corresponding statements for uncentered words. The product in (3) contains the actual interacting vacuum $p\,d\nu_N$. It is not being replaced on macroscopic sets by a Gaussian gauge measure.

For a fixed microscopic patch the [gauge limit](simple_microscopic.md) can now be used too. First put the slots in an ordered patch tree frame. In that frame the joint law on the internal gauge links and the gluino polynomial differs in coefficient variation by $o(1)$ from the product of the **restored** link law of Microscopic fields and the fixed free vector. One can equivalently rotate both the free vector and the tree-gauged links with the same sampled site rotations. Here the patch size in lattice units is fixed, and the vacuum comparison is for one patch. Formula (3) itself permits a fixed number of slots with arbitrary separations.

## 2. Two invariant readings

By (8) of Local mass it suffices to read the expectation of the mass at one on the selected sites and the overlap with $v_E^0$. Both are products of singlets of the components. The first is a product of the polynomials $\prod_{a\in E_c}(1-\tfrac12 X^T C 1_a X)$ over the pairs of a component $E_c$. The second takes the scalar product of the ordered centered word with the unit vector in the direction of the free vector in that component. The latter has norm bounded above and below by fixed positive constants since the number of sites is fixed, (2) is bounded in position space and the vacuum coordinate is one. Both test tensors are invariant under simultaneous color rotations at the root. They are finite sums, with uniformly bounded coefficients and a fixed degree bound. The constant terms can be removed before the calculation and restored by linearity.

We give the needed scalar estimate for any product of such even test polynomials, one per component. More generally allow any fixed number of even color singlets at prescribed lattice sites, each made of a fixed number of raw centered slots transported to a common root of that singlet by paths of total length $\le C_k H_N$, with bounded coefficient tensors. The roots can be close or far apart. All the paths must be short on the chosen lift, which is automatic for the component calculation. Denote their ordered product by $A$, and its expectation on the gauge and gluino system by $\omega_N(A)$ with the single vacuum division. Define $\omega^0(A)$ from (2), setting transports to identity and taking all Wick pairs, **including between distinct singlets**. With empty coordinate signs and spin cuts taken as above, the estimate is
$$
                     |\omega_N(A)-\omega^0(A)|
                                      \le C_{D_{\rm box},k}\epsilon_N .       \tag{5}
$$
No spacetime average, Taylor subtraction of the singlets or derivative on a smearing function appears here. The remainder of the proof through section 5 is devoted to (5).

## 3. Propagating a fixed number of localized marks

Give each singlet its own even square-zero variable in the microscopic exponent. Start with just its undivided insertion at the prescribed site, *raw* in the sense of Raw. No initial mixed terms are used. For a nonempty label subset $I$ write $A_s(I)$ for the remaining nonscalar connected arrays, $w_s(I)$ for the new scalar at $s$, and $|\cdot|_1$ for the sum of absolute array norms over all roots. Work throughout with evaluated marks. In particular a specified child is propagated once without any $L^4$ factor. The coefficient has the root-to-label distances in its cover norm. These are the total norms of Window, with the actual order of link derivatives and the assigned slot weight at that scale.

At the physical start $|A_N|_1\le P^C$ for each singlet, allowing the first-step raw estimates there. There are boundedly many paths of length $O_k(H_N)$ within one $O(b)$ ball. Their covers have bounded size. At order $R=J_N+1$ the cost of differentiating in the good arguments is bounded by $C'_{J_N}(1+b)^{C'_{J_N}}$ by the product rule, unitarity, and the chart derivative bounds in Columns. This includes the placement of derivative anchors. The bad part uses only bounded values and the prescribed failed-site gain. The weight of each exposed slot and every fixed product of these costs are absorbed in $P^C$ by the delays. One may explicitly delay until the exponents of $1+b$ here are at most $u^{1/5}$. There is no summation over choices of the prescribed paths or starting site.

For the downward recursion linear propagation of a remaining mark at a step of ratio $R_s=L_{s+1}$ costs $C_{J_{s+1}}R_s^{-3}$ in the total norm, by Raw and the absence of a one-slot or one-color invariant. One can instead cost the first raw step by a scale polynomial and start this estimate on the next step. A forcing merging $l\ge2$ parts costs a scale polynomial times the product of their total norms. For the latter bound, keep the distinguished occurrence as in Raw, using each of the other total norms as an upper bound for its per-root norm. This is the same proof as the joint growth estimate (7). It works when two different paths use the same link, since both occurrences are kept. Scalar extraction costs at most a scale polynomial. An extracted number never forces a further connection. The finitely many low levels can be estimated with finite constants by absolute summation. These statements apply to the **actual** marked arrays in the presence of all the unmarked terms and exceptional branches.

In detail, for $N-K\le s<N$ the ratio is $L=L(J_N)$ and each linear multiplier is at most $L^{-29/10}$. Follow one initial label to a term at $s$. There are at most $k-1$ steps with a merger in the whole tree, replacing a linear bound by a cost at most $P^C$. At a merger, $L^{29/10}$ can also be included in that cost by delay. Summing the choices of levels costs $(1+K)^{C_k}$. The scalar uses a possible loss of one final gain. Thus
$$
              |A_s(I)|_1+|w_s(I)|\le P^C L^{-29(N-s)/10}.          \tag{6}
$$
In particular $P^C L^{-29K/10}=o(\epsilon_N^j)$ for every fixed $j$. For propagation below $s_*=N-K$ the same counting with nonconstant ratios bounds the total remaining scalar and final arrays by $P^C L^{-29K/10}$. To see this without a factor $N$ for each step, below $s_*$ retain a geometric gain $2^{-1}$ per linear propagation after the fixed finite early levels have been set aside. To an output $n$ steps below $s_*$ there are at most $(1+n)^{C_k}$ choices of merger levels, at most $k$ missing linear gains on the distinguished line and at most $k$ scale polynomial costs. Each such polynomial is at most $P^C$, by monotonicity of $x_s$. Sum the geometric series. The same argument with the final array at a fixed level and the absolute summation and vacuum bounds of Vacuum and [Positive products](simple_positive.md) shows that this term after normalization costs at most $C_{D_{\rm box},k} P^C L^{-29K/10}$. One factor with a surviving label suffices. All other label sets have summed bounds at most $P^C$. In particular to evaluate (5) we are left with the exponential of the scalars through $s_*$, with error smaller than $\epsilon_N^j$ for every fixed $j$. Only finitely many terms of this exponential are read.

## 4. Reading the scalars in the last $K$ steps

Use the forms of Window (16) in the last $K$ steps with reference $\beta_N$ in the link coordinates. Allocate to every label its actual maximal number of slots, with the sum as the bound for a subset. A contraction removes two and the linear end replacement preserves the number. In the flat calculation here one needs only spinor slots. In particular an incoming curvature has no normalization to be estimated. Set
$$
                          \kappa=1/\log x_N .
$$
For large indices this is below the upper rate allowed in Window (19), since the reciprocal rates in Bands and Window are delayed. The inverse powers lost when summing with this rate are powers of $\log x_N$, absorbed in $P^C$. On this interval $b_s/b\to1$ and $x_s/x_N\to1$ uniformly by the increment bound of Flow. The input exponential weight $e^{C_k\kappa H_N}$ is $x_N^{o(1)}$, and for any fixed $\theta>0$ the cost of a tail at length $\theta b_s$ is at most $x_N^{-\theta/2}$. Both facts are needed. Taking the cover exponential rate as the weight per *microscopic bond* would not give the first fact. The actual cover counts $b_s$-scale pieces.

At the start use the flat monomials of the singlets, with their color tensors and positions unchanged. In the covariantization of Window transport on axial paths and include the good tests. Compared with the prescribed transports, on a good box the difference contains a short loop differing from identity by $C_k(1+b)^C t_N$, by contracting through at most $C_k b^2$ good faces. In the differentiated norm one can also see this by using the axial chart. A nonconstant derivative on either transport includes a factor $t_N$. The constants for all additional derivatives and positions cost $P^C$. Agreements of indicators are made on the enlarged common box, assigning failed comparisons to the actual exceptional terms as in Bands. The raw start on the unsuccessful part uses the gain of section 3. Thus the starting error in the one-step estimate is at most $P^C t_N$ up to these failed terms. The same argument works when the original path repeats a bond.

For clarity, the following are the steps in applying the flat comparison. Let $F_s(I)$ be the flat form without its constant and $w_s^0(I)$ the extracted constant from the connected recursion (18) of Window. The flat contraction for two **raw** incoming arguments at $N$ uses $M$, the rectangular matrix in [Phase (2)](../overlap_current_phase_dec25.md). At all further steps the arguments are regular with projected contraction $M-P_{s+1,N}$. Here $P_{s+1,N}$ is the occupied band of Bands, unrelated to the number $P$ in (1). Open ends have the same formula for either start. This follows from the rectangular identity on the full exterior algebra, first for one removal and creation, then by expanding the paired minors of their ordered lists. The raw $X$ anticommute. At the first contraction the regular subtraction would incorrectly change a finite lattice contact. The change to the raw kernel is by a localized projection with the derivative and tail bounds of Bands. It does not change any of the norm estimates in (20)–(22) of Window.

* For a connected flat graph retain paths from its root to every open slot and to the most distant projected label. At most one more path than the degree budget is needed. The factor $1/L$ on the input distances and the bound on $\kappa$ give (20) of Window. A spanning tree sums the other roots, and one retains the total norm on the distinguished root. Exponential summation for each end, contraction and bounded change of parent costs at most $P^C$. The fixed color tensor is transformed linearly at the flat step, with the identity on its individual colors and a Kronecker pairing on contractions. No choice of a classification of higher invariant tensors enters this estimate.
* Terms with a remainder are propagated with the actual absolute bounds. In the other terms, an extra unmarked regular occurrence, a fitted wave difference or a seed and its changes costs $P^C t_N$ relative to the marked product, using the simultaneous increases of Raw section 3. The same applies to failed branches of the common indicators. In a principal marked term the ends and contractions are replaced by their flat values by Bands and the differentiated replacements in Window. Transports, changes of frames and the holonomy of a connecting loop give $P^Ct_N$ including Gaussian moments. This uses the $t_s$ chart on the slow arguments and the $O(\beta_{s+1}^{-1/2})$ size of each affine noise coordinate, with $t_s/t_N=O(1)$ in this interval. There is no residual dependence of the resulting spin-only polynomials on the gauge noise or the tree tags.
* The common-box restriction of the forms and the comparison to the full kernels leave the discarded terms bounded by $P^C e^{-c\kappa b_s}$ or $P^C e^{-c'_{J_N} b_s}$. In the first estimate one chooses a fixed fraction of the ball for the slot cutoff as in Window (22) and keeps a fixed fraction of the exponent in (20). The profile and seed errors are smaller still by the delays. The constants in $c$ can depend on the fixed number of labels and degree, with $c>0$ independent of $N$. To use a finite torus choose the lifts of section 1. The projected roots stay far from the selected cuts through these steps. At $s_*$ their margin, up to a bounded rounding error, is at least $n_{s_*}/(4k)$. If supports do not fit a common box, the omitted connections require a long slot, long line or long cover as in Window. Terms winding to images across the cut have an extra distance of order $n_{s_*}/k$ in the lifted sum. This is much greater than $b$ and absorbs the finite changes of the support radii. Signs on the actual short lifts are unchanged. The same argument works for any fixed collection of paths with an empty cut margin that is a fixed fraction of the period.
* These comparisons use the proofs of Window in total norms. At a fixed index the flat color identity on a line has norm one. Passing to the $4d$ slots only increases the constants per line and the finite derivative budgets. The ordered exterior reduction for nonprincipal terms and the sums over exceptional sets are exactly those of Columns sections 2–3. In particular the finite average is the one modulo $2h^\vee$ and does not project the actual sources to charge zero individually.

Writing $R_s(I)=A_s(I)-\mathcal C F_s(I)$ with the stated covariantization, the resulting form and error bounds are
$$
 \begin{split}
 |F_s(I)|_{\kappa,1}+|w_s^0(I)|
   &\le P^C\sum_{\pi}\prod_{J\in\pi}|F_{s+1}(J)|_{\kappa,1},\\
 |R_s(I)|_1+|w_s(I)-w_s^0(I)|
   &\le P^C\sum_{\pi}
       \left\{\prod_{J\in\pi}(f_J+r_J)
                       -(1-x_N^{-c_1})\prod_{J\in\pi}f_J\right\},
 \end{split}                                                       \tag{7}
$$
for some fixed $c_1>0$, where $\pi$ runs through partitions of $I$, $f_J=|F_{s+1}(J)|_{\kappa,1}$ and $r_J=|R_{s+1}(J)|_1$. We may decrease $c_1$ once for the raw start. Each iteration tree has at most $C_k K$ vertices. Its input product is at most $P^C e^{C_k\kappa H_N}$, its number of choices at most $\exp(C_k K)$ by the fixed partitions, and $P^{C_k K}e^{C_k\kappa H_N}=x_N^{o(1)}$. Every error term has at least one $x_N^{-c_1}$ factor or the initial error, so
$$
         |F_s(I)|_{\kappa,1}\le x_N^{o(1)},\qquad
         |R_s(I)|_1+|w_s(I)-w_s^0(I)|\le x_N^{-c_2}                 \tag{8}
$$
for some $c_2>0$. This estimate uses $K$ *at the end* of the history. No steps beyond the physical cutoff occur in (7).

## 5. Reading the last flat remainder

Under composition of flat Gaussian expectations the log of the initial moment generating polynomial is the sum of all $w_s^0$ through $s_*$ plus the connected expectation at $s_*$ of the remaining forms, as in Window (23). For spin slots, with $G$ the graph over plus spin, the identity used for each line is
$$
  (G_{\rm fine}-P_{\rm fine})
      =(M-P_{\rm fine})+E_h(G_{\rm coarse}-P_{\rm coarse})E_p^\dagger .
                                                                    \tag{9}
$$
At the very first step omit $-P_{\rm fine}$ in both places as explained above. This proves the composition directly for distinct slots and for repeated ones by the alternating formula. It applies to the convergent Fourier integrals on the cover by removing the null momentum, whose pole is locally integrable. At the microscopic level $G_{\rm fine}$ read on $X$ has centered kernel (2) by Words and the flat Wilson symbol. This also fixes the mixed-chirality signs. All the exponent labels here are even.

The estimate $|F_{s_*}|_{\kappa,1}\le x_N^{o(1)}$ alone would not justify dropping this last connected expectation. Use the coefficient recovery of Corrections section 3. With $U(F)$ the sum of the absolute ordered coefficients weighted by $\prod_\xi(1+|\xi|)$ over all roots,
$$
    U(F_{s_*}(I))
          \le P^C\left(|A_{s_*}(I)|_1+|R_{s_*}(I)|_1+
                         e^{-c\kappa b_{s_*}}|F_{s_*}(I)|_{\kappa,1}\right).
                                                                    \tag{10}
$$
Indeed on the common short lift put the links to one and recover the prescribed multilinear coefficient in the **formal** ordered slots. There is no inverse of a band projection. The polynomial weight and the sum over the bounded degree in the box are paid by $P^C$. The tail uses (20) of Window and a decreased rate. The remaining kernel of the projected Wick state is bounded by $C'_{J_N}$ by Bands, since its graph has an integrable pole and its projection is smooth. All the connected expectations of these remaining forms are therefore smaller than $\epsilon_N^j$ for each fixed $j$, by (6), (8), (10). By (9), the sum of the scalars hence agrees with the free log polynomial to this precision. Re-exponentiation at fixed degree costs at most $P^C$ by (6), or a fixed constant by the free bound in (2). Combining with the actual expectation after (6) proves (5).

## 6. Conclusion and a separated estimate

The free target used in (3) satisfies the norm equality of Local mass. For one component, approximate the infinite-lattice vector by normalized free antiperiodic tori, using (2) and Riemann convergence with the $1/|p'|$ singularity. In detail, the grid sum in a ball of radius $\eta$ has limsup at most $C\eta^3$ by shell counting. On the complement use a smooth cutoff and ordinary Riemann sums. The mass functional and the norm are continuous at fixed degree. For several components both multiply under tensor product, since the mass reads even words only.

Apply (5) separately to the two scalar readings in section 2. In the full free calculation any pairing between components has at least two such lines, since every component carries even degree. The length of each is at least $H_N$ on the chosen lift. Consequently the errors in the total mass and the normalized comparison overlap relative to the component product are at most
$$
                      C_{D_{\rm box},k}\epsilon_N+C_k H_N^{-6}.
$$
With only one component the second term is absent. Each target reading is $\|v_E^0\|_2$. Use (8) of Local mass. This proves (3) and (4). Notice that the two readings needed the ordinary signed marked estimate only on these **two singlets**. The variation conclusion does not involve changing a gauge distribution by dividing a word by a zero Pfaffian.

One application is the absolute bound on deleted words in the proof of the separated supercurrent relation. For $k$ raw or centered microscopic slots, (4) bounds the integrated absolute value of the empty-output word against any gauge-history coefficient of modulus at most one by $C_{D_{\rm box},k}\mathcal Z_N$. The site choices may be anywhere on the torus. In particular this bound has **no** factor growing with $x_N$ for fixed $k$.

To see the use of this estimate take the two individual field equations (1) of [Current](simple_current.md). A separated spectator can be a physical polynomial with all its ordered sublist terms, or include a fixed-level local gauge observation or finitely many auxiliary letters with the buffer and support conditions of [the separated deletion calculation](../overlap_physical_current_deletions_dec26.md). Use the actual reduction to the fine words in sections 2–3 there. Each fixed-degree physical stencil and its local counterterms expand into at most a power of $a_N^{-1}$ terms of polynomial cost by Columns (6), including summed positions and the finitely many profile derivatives. A bounded gauge coefficient on the prescribed separated supports requires no link derivative. For an auxiliary row from level $l$ use the counting norm bound in section 2 there,
$$
            (4d V_N)^{1/2}M_{l,N}^{-1/2}
                            expBig(	frac12sum_{l\le s<N}|z_s|\Big).
$$
Indeed the real orthogonal changes for the transport have norm one, the normalized averaging and its row factor give $M_{l,N}^{-1/2}$ and each fitted wave $z_s$ costs at most $e^{|z_s|/2}$, as in [Variation (7)](../overlap_joint_schedule_variation_dec26.md). Use Cauchy–Schwarz for counting only at the last level. The waves are uniformly bounded by Flow and $3^{N-l}\le M_{l,N}$. Conditional laws of all unused auxiliary choices integrate to one. The neighborhood induction in the cited deletion calculation uses $8L_{s+1} b_s-b_s\ge8b_{s+1}+2$ and is unchanged at the delayed widths. Apply it to the union of reads and take conditional expectations **before** applying Haar integration by parts. This proves that all remaining coefficient functions, including hard indicators, stay independent of the varied bonds by the given margins. Thus the reduction leaves bounded-degree fine words with at most a fixed power cost, with the actual signs, hard indicators and separated support.

Project the spectator on the opposite charge to the equation piece using the genuine $\mathbb Z/(2h^\vee)$ action. The projection has finite cost, leaves its supports unchanged, and gives the same paired expectation with the **whole** equation by charge conservation. The deletion identities of [Composite contacts](../overlap_composite_contacts_dec25.md) then leave one or two deletions with a kernel $(1-D)C^{-1}$ or an entry of the link derivative of $D$ with possible charge factors. At least one endpoint reaches from the varied site to the separated word. The grouped-power proof of Start on the actual collar gives $C e^{-c\delta/a_N}$ for separation $\delta>0$ after summing chains. Any freely summed endpoint, the factors of $h_N,t_N$ and the number of variations cost at most another power. Applying (4) to each remaining word proves, for either equation separately, each charge piece and each fixed period,
$$
              |\omega_N(\mathcal E_i^{(r)}(f)\,W)|
                \le C_{D_{\rm box},W,f}\,a_N^{-C} e^{-c\delta/a_N}. \tag{11}
$$
The same reasoning applies to any bounded extra coefficient after the deletion identities. Before them, dependence of a spectator on the varied links or an overlapping spin slot would introduce a new contact. Equations (3)–(4) alone do not remove it.
