# Transferring local directions together with the original stencils

This proves the estimates used in [the local Ward comparison](local_ward.md). Use the revision, reference names, trajectory and hypotheses there. Further inputs at that revision are

* [Startup (1)–(5)](../overlap_breaking_multiple_start_dec28.md) for the whole physical list, [Marks sections 2–4](../overlap_order_marks_dec26.md) for records and restoration, and [the raw Borel estimate (1)](../overlap_spectrum_local_dec25.md),
* [Words (1)–(3)](../overlap_occupied_words_dec24.md), [Adjoint (1)](../overlap_mixed_local_dec25.md), [the complete exterior operation](../overlap_local_ward_readings_dec28.md#2-a-multiplication-with-additional-prescribed-letters) and [raw letters, section 2](../overlap_division_sites_dec24.md),
* [the common step (1)–(4)](../overlap_schedule_step_dec26.md), [one-occurrence products in the proof of (6)](../overlap_coincident_marks_local_dec26.md) and [the geometric limits (1)](../overlap_joint_schedule_limits_dec26.md).

In all estimates $M^{o(1)}$ means a bound by $C_\epsilon M^\epsilon$ for each $\epsilon>0$, on the fixed list. This includes fixed powers of $y$, finitely many endpoint costs and $\exp(C y^\delta)$ at any fixed $0<\delta<1$. One cannot pay one such allowance independently at every step. We use the choices $C_j\le L(j)^{1/j}$ for the pre-ratio constants at the required fixed orders as in the one-occurrence products just cited. In particular a product of these constants over a whole linear interval costs $M^{o(1)}$. The proof only uses the selected increasing ratios and their eventual starts. It does not send a fixed-ratio constant through an infinite interval.

## 1. Bookkeeping at the original sites

Use square-zero labels, odd on all physical and fermionic directions, even on scalar gauge tests. Define the price $d_i$ and a growth exponent $b_i$ as follows. The subscript 7 or 9 is twice the physical engineering dimension. The new $d_i,b_i$ are unrelated to the period and the cover radii.

| Label | $U_9$ | $U_7$ | $E$ | $O$ | $Y$ |
|---|---:|---:|---:|---:|---:|
| $d_i$ | $-1/2$ | $1/2$ | $3/2$ | $5/2$ | $4$ |
| $b_i$ | $1/2$ | $1/2$ | $1/2$ | $1/2$ | $1$ |

For a set $I$ write $D_I=\sum_{i\in I}d_i$ and $B_I=\sum_{i\in I}b_i$. We will keep a stronger bound on a lone $U_9$. An estimate **per anchor** means the supremum over the anchors of the sum of the regular and exceptional array costs there, with scalar extraction recorded on its own step. We use evaluated profiles, six ordered derivatives and two moments as in Local, with the prescribed cover reserve. Scalar numbers already extracted continue in a separate exponent. An increment remaining in the packing is still counted in the arrays even if it has zero slots.

Here are the actual microscopic vertices, before the first integration.

1. The explicit numerical-in-the-fermions forms in [the source polynomial (1)](local_ward.md#2-source-convention) at a common fine site have $a^{D_I}$ from their rows. They may be gauge dependent. The local gauge average starts with $a^4$.
2. In each original stencil retain all choices of replacing some centered letters by $C^{-1}(F^T\xi+r)$, with signs from its own order. This is polarization by the physical placeholder. Each replacement is at the actual site of the letter. Keep the entire remaining centered stencil, including any lower-slot term already present. In particular a degree-three term may be left with two, one or no letters. There is no equation self-pair after the combined correction.
3. The $r$ in the centered characteristic polynomial supplies the ordinary centered letters. The two output multipliers use the local rows with $C^{-1}$ as **adjoints on the far left** of the raw lists, by Adjoint (1). They are taken in reversed order for right multiplication with the original source signs, also when a centered subword is present. Indeed commute the new leftmost adjoint through just the bra's output letters and use $X^\dagger\Omega_+=0$. The mixed anticommutator gives the actual substitution column on precisely the deleted output letter. Thus this procedure neither contracts through the incoming physical list nor assumes any independence of the column. Keep this order at every rank.
4. Insert the bilinear (2) of the comparison in the centered list when the two indicated labels have been chosen for that vertex. We will prove its bare size is at most $a M^{o(1)}$, consistent with $D_I=1$.

One precise way of keeping the order in step 3 is to multiply the two graded exponentials, adjoints first, all centered vertices second, beside the scalar factors. Use the permutation obtained by bringing the source markers to their specified order. Within each of the two lists the fermion arguments anticommute. The ordered determinant rule for the union uses the contracted kernel in its actual order, including on a shared canonical coordinate. If two different raw types use that same coordinate one may retain separate list indices. For the first-step estimate this costs only a constant per fixed raw slot since there are finitely many marked ends. The ordinary acceptances of the two unmarked lists are unchanged. Equivalently the ordered Wick rule keeps the additional mixed scalar contractions with the order of their two types prescribed. The induced word on any sublist has exactly the same order, a requirement for the connected expansion.

Each connected bare vertex has per-anchor price
$$
                           M^{o(1)}a^{D_I}.                        \tag{1}
$$
For $U_9$ this uses the coefficient and chain bounds of [Paths section 2](../overlap_unmasked_paths_dec28.md), Startup for the collar and the common choice of $Z_N$. For $U_7$ use the clover coefficient with its extra $a$ and the bounded current ratios of Current. Direct shifts have the corresponding site powers with no independent sum over that shifted site. At a specified hit on an overlap chain choose the affected block before summing in both directions. The derivative kernel has two such sums even at a prescribed interior link. Startup section 3 bounds the sum with any fixed additional power of the chain length, including those from neighboring stencils. As in Startup (2), the singular face factors are treated together with their single weight. Estimate (1) on a failed face is a startup price in this sense, never a supremum of the isolated logarithmic derivative.

For clarity, at a joint raw vertex involving a Borel function and a physical stencil hold the **union** of the possible regular non-tree arguments of the Borel factors, including all choice stencils. Gauge transformations on the slice cancel against the remaining letters and contracted color indices. Use the wider protectors and the coordinate change of Local section 2 on this union. The Jacobian cancels on returning to the evaluation variables. The density score through order six has Gaussian degree at most twelve, and the support powers from it and from the differentiated smooth factors use the same spare cover. At a shared exceptional component take its actual values and the single collar bound of Startup (2)–(4). These arguments allow arbitrary repeated local stencils. The one cost for the initial step can be $M^{o(1)}$ by Local (5). The grouped chain bound, including the finite support enlargements at the replaced slots, still sums against $e^{-c n}$ at chain length $n$. This proves (1) through the **first** push, also for the sum of the connected terms joining several raw vertices. For that assertion use the product of their prices in Startup (5), with the extra fixed raw choices just described. It is important that neither the polar functions nor the rank decisions have to be differentiated.

## 2. Linear and connected estimates

Write $G_s(I)$ for the nonscalar increment, $W_s(I)$ for the number on its exit step, and $L=L_{s+1}=m_{s+1}/m_s$. For one occurrence the per-anchor costs of the map $\mathcal T_s$ and its scalar operation are at most $C_j L$ in even parity, $C_j L^{1/2}$ in odd parity, after the $L^4$ children are counted. These follow from the weights $3,7/2$ in Local. We also use
$$
 \|\mathcal T_s A\|+\|{\rm scalar}_s(A)\|\le C_j\|A\|
       \quad\text{if $A$ is even with }P_3 A=0                    \tag{2}
$$
for a numerical array with its constant already extracted. Here $P_3$ is the per-anchor reading of Columns, including the prescribed short cutoff. To check this restricted-order form of Columns (2) take weight four. The only lower positive reading is the two-slot value on constant spinors at identity. After it vanishes, a first difference of a spinor gains one $L^{-1}$ above $L^{-3}$. Four open slots already cost $L^{-6}$. With two open slots a gauge correction costs at least $L^{-2}$ in addition to $L^{-3}$, using radial gauge and the gradient identity there. For a scalar term the constant was extracted and the first differential vanishes by color. The two curvature factors or their Taylor remainder cost $L^{-4}$. Long inputs, contracted pairs, forced terms and aliases are in the reduction of Columns section 2, with the orders of Local. More explicitly, truncating only that Taylor calculation at order four needs $P=2$ and $R\ge 5$, within the two moments and six derivatives retained here. The high-order unmarked estimates and the ratio choice have not been lowered. This gives $C_j L^{-4}$ per child. The linear bound also controls $P_3$ of the output after a change of pre-ratio constant by the reserve for the reading. These arguments concern numerical arrays after the first push, irrespective of regularity in the site labels.

The nonlinear cost on a partition $I=\coprod_{\ell=1}^q I_\ell$, $q\ge2$, is at most
$$
                 C_q\,p_s^{q-1}\prod_\ell\|G_{s+1}(I_\ell)\|,       \tag{3}
$$
including any new number. Here $p_s$ is the scale polynomial of Products (7), with the fixed cover and derivative changes of Local. A partition counts an actual joining, so the number of such factors along a tree is bounded by $|I|-1$. The choices of joining levels contribute at most $(1+N)^{|I|}$, also $M^{o(1)}$. We use this estimate on the preexisting background at each step. There is no smallness assertion about a bare integrated source of strength one.

For a singleton $U_9$ use Release (2) throughout,
$$
             \|G_s(U_9)\|\le M^{o(1)}a^{-1/2}H_s^{-1/2}.           \tag{4}
$$
In particular the original normalized row with its full signed profile is kept until it actually meets another marked input. The stronger estimate (4) would not follow from absolute summation over the original sites. For a current use $M^{o(1)}a^{1/2}H_s^{1/2}$. For every fixed nonempty set with at most one physical occurrence the general bound, apart from the improvement in section 3, is
$$
       \|G_s(I)\|+\|W_s(I)\|
              \le M^{o(1)} a^{D_I}H_s^{B_I}.                       \tag{5}
$$
To prove this use (1) at the top, (3) at a joining and the one-occurrence bound over the remaining interval. The sum of $B_{I_\ell}$ is $B_I$, at least one in even parity and at least $1/2$ in odd parity. A singleton $Y$ starts with exponent one for this reason. The cost of one step for the extraction in (5) is included in these bounds. Use the products of pre-ratio constants and the finite joining count above. A scalar with odd total parity is zero. Numerical exponentials previously extracted do not enter (3).


## 3. The six-dimensional correction

Take $I=(U_9,E)$. Here $D_I=B_I=1$. Estimate (5) alone gives $O(M^{o(1)})$ at fixed output level. We now prescribe the missing initial matrix. This prescription works for evaluated bounded site weights, also when they jump between neighboring sites.

The even positive-weight-three reading space is exactly
$$
       V_3=\left(\Lambda^2(\mathbb C^4\otimes
              \mathfrak{su}(2)_{\mathbb C})^*\right)^{SU(2)}
                \simeq\Lambda^2(\mathbb C^4)^* .
$$
Indeed a linear covariant curvature derivative is color adjoint and the only invariant on two adjoints is the symmetric metric. No equation of motion or spin projection has been applied. Use the six real-coordinate spin pairs with complex coefficients. At $N$ take the normalized centered bilinear stencils in these coordinates as right inverse to $P_3$ (including the two slot units). Use Columns (4)–(7) on the constant test with just this weight. Denote the resulting column at one anchor by $\mathcal D_s$ and its matrix by $\mathcal M_s$. Thus
$$
 P_3\mathcal D_s=1,\quad
 \sum_{u\ {\rm child\ of}\ o} T_s\mathcal D_{s+1}^{u}
       =L^4\mathcal D_s^o\mathcal M_s,\quad
 \|L^{-4}\mathcal M_s^{-1}\|\le C L^{-1}\le\tfrac12               \tag{6}
$$
on the late levels. The factor $L^4$ is essential. The matrix estimate uses the leading $L^{-3}(h_s/h_{s+1})^2$, the neighboring slot ratio at most two and the error in Columns (5). Only the aggregate over all children is used. The first projection on a genuine physical start and the uniform bound on the columns are those of Columns, with no Borel factors attached to these six calibration stencils.

Choose a stop $r$ at the first level with $m_r\ge\exp(y^{1/10})$ so $m_r=M^{o(1)}$. The power variant uses $m_r\ge M^\kappa$ instead, for $0<\kappa<1/4$. We only need $t<r<N-1$ eventually. At the first step let $A_{N-1}^o$ be the nonscalar at the pair label in the original connected map with **zero** new vertex (2). This includes the explicit direct incidence at every stencil, all ordered terms from the output multiplication and the nonlinear meeting of the two singletons. In general write $R_s(I)$ for the forcing at this degree from proper sublists, using this same first-step convention. For $s<N-1$ there are just two incoming singletons in the forcing. Formula (4), the $M^{o(1)}a^{3/2}H_{s+1}^{1/2}$ bound on $E$ and (3) give
$$
             \|R_s(I)\|+\|W_s^{\rm forcing}(I)\|
                             \le M^{o(1)} a .
$$
At $s=N-1$ take $R_{N-1}=A_{N-1}$, with (1) for its bound.

Use the following two passes, specializing Products (4) to numerical arrays and this moving stop. Start $Q_N=0$. For $N>s\ge r$ in descending order, then $r\le s<N$ in ascending order, set
$$
 \begin{aligned}
 A_s^o &= (\mathcal T_s Q_{s+1})^o+R_s^o(I),&
 z_s^o &=P_3 A_s^o,& Q_s^o &= A_s^o-\mathcal D_s^o z_s^o,\\
 v_r^o&=0,&
 v_{s+1}^{u}&= L^{-4}\mathcal M_s^{-1}(v_s^o-z_s^o)
                && (u\text{ a child of }o).
 \end{aligned}                                                     \tag{7}
$$
Use $\mathcal D_N^u v_N^u$ for (2) of the comparison. The sign in the upward pass is minus on $z_s^o$. Every child of a given parent gets the same transported vector, even for different measured weights at the children. This makes (6) applicable exactly. The original connected pair after adding the vertex now has
$$
                  G_s^o(I)=Q_s^o+\mathcal D_s^o v_s^o
                                   \quad(N>s\ge r).                \tag{8}
$$
To verify (8) apply (6) to the correction in the preceding level and add $A_s^o$ from (7). At the raw level the new bilinear is used by the linear map, with no simultaneous insertion of its two consumed labels. Future nonlinearities of higher source degree still use the full corrected pair.

By (2) the cost of propagating each $Q_{s+1}$ through the projection in (7) is a pre-ratio constant. The column and reading constants are included, as in Columns (10). Use their product bound over the linear interval, then the $O(1+y)$ possible forcing levels. This proves $\|Q_s\|+\sup_o|z_s^o|\le a M^{o(1)}$. The geometric sum in (6) gives $\sup_u|v_s^u|\le a M^{o(1)}$, also at $N$. The raw unit changes are covered by Step (3). The nonscalar and the newly extracted scalar per anchor therefore satisfy
$$
 \begin{cases}
      a M^{o(1)}, & N>s\ge r,\\
      a M^{o(1)}\,m_r/m_s, & t\le s<r .
 \end{cases}                                                       \tag{9}
$$
For the scalar at an exit one can allow a single extra ratio using (5) of Columns and the general one-step bound. It fits in $M^{o(1)}$. Below $r$ sum each forcing followed by the unrestricted weight-three evolution. This proves (9). Equations (5) on larger sets still hold since the new raw price is (1). All maps and stencils in (7) are the same on a proper sublist and in its larger word. They do not depend on observations of the output.

## 4. Counting what can survive

First use the stop $m_r=M^{o(1)}$ just chosen. For one or zero physical labels other than the corrected pair, the total price at $t$ from (5) is $M^{o(1)}a^{D_I-B_I}$. The sum over levels and positions of the exiting numbers costs at most
$$
  C_d M^{o(1)}a^{D_I-4}\sum_s H_s^{B_I-4}
            \le M^{o(1)} a^{\min(D_I-4,D_I-B_I)} .                \tag{10}
$$
In the last step the count of levels even in the borderline case is $M^{o(1)}$. For the corrected pair (9) gives $aM^{o(1)}$ at $t$, and at most $a^{-3}M^{o(1)}$ in numbers. A few useful distinctions follow.

* Pure local directions lose $D-B=1,2,3$ respectively on $E,O,Y$ in powers of $a$. A number requires even odd-marker count. The only nonempty pure sets with $D\le4$ that can supply one are $EE$, $EO$ and $Y$.
* With a current the nonscalar power is still at least one whenever there is a local tag. The only possible numbers with $D\le4$ have labels $U_7E$ or $U_7O$.
* With a $U_9$ the general power loses one. The only failure to reach one for a mixed set was $U_9E$, repaired by (9). Numbers with $D\le4$ can have labels $U_9E$, $U_9O$ or $U_9EEE$. All larger nonzero scalar types have integral $D\ge5$.

These are statements in the connected arrays, before exponentiating. In particular a large pair number times a small ordinary error is not bounded as a negligible error in the unaltered product.

Here are the details for two or more separated physical supports. We record both the spatial issue for the new raw coefficient and the estimate for subsequent meetings. In (7) the input from $U_9$ can be transported at the crude one-occurrence cost if its fine position is to be followed. At fixed degree the resulting cost is at most a fixed power of $M$, including the count of all positions. All ordinary linear steps keep the parent of an anchor. At a nonlinear joining the records of the two inputs are on the joined cover, and a projection onto a column in (7) is at that joining's assigned anchor or an ancestor. The upward pass stays in the descendant tree of the source at $s$. It follows, by the quantitative localization in section 5, that up to errors better than all mesh powers one can require the new raw coefficient to be within a vanishing physical distance of its own $U_9$ support. In particular the corrected pair can be used as one input in the geometric separation argument.

At a first connected meeting of entries from two different physical supports on the step to $s$, prior entries still contain their physical records, or the just described anchors of added stencils. With the supports shrunk by at most half their fixed margin, that meeting costs an extra
$$
                      C e^{-c m_s/b_s}                             \tag{11}
$$
from the spare cover, as in Products section 5. Keep the support of an extracted number on that step. In applying this to a nonlinear term use the **output** reserve of the rooted sums, so the estimates for its inputs are the actual evaluated singleton bounds. Alternatively partition the input terms by their recorded supports before spending the spare cover. All terms carrying a given physical label have the corresponding record within the enlarged support. A raw chain spanning two separated supports already has the requisite gain by Startup. The same bound applies on a step between two later clusters with different physical records.

For precision, a connected entry carrying at least two physical labels, including its newly extracted number, is bounded per anchor for every fixed $A>0$ by
$$
     C_A M^{o(1)}m_s^{-A}
         \begin{cases} a,&\text{some local tag present},\\
                        1,&\text{otherwise} .
         \end{cases}                                               \tag{12}
$$
Induct on the size of the set. A first joining of different single-physical inputs uses (11). A pure physical singleton costs at most $M^{o(1)}m_{s+1}^{1/2}$ by (4) or the current estimate. A nonempty local input with at most one physical label costs at most $aM^{o(1)}$ uniformly by (5), (9) and the list above. The finite polynomial powers of $m_{s+1}$ are paid by (11) with arbitrary powers to spare, since $b_s=O((1+\log x_s)^2)$ and one ratio is harmless. A forcing already containing a multiple-physical input uses the induction hypothesis with a larger power. Follow either forcing by a linear interval. It costs at most $M^{o(1)}m_l/m_s$ from its level $l$ down to $s$. Starting with power $A+2$ absorbs this and the sum over $l$. This proves (12). Exponentiating **separate** entries is not a meeting. Summation of (12) with $A>5$ pays the volume at each level and the sum over levels. This proves the two bullets in the comparison proof.

## 5. Support and scalar tail

We spell out the placement claim in section 4. Choose $r$ as in section 3 and $R_*=m_r^{-1/2}$ in fixed physical units. Thus $R_*\to0$ and $m_r R_*\gg (\log M)^A$ for every fixed $A$. One can require in the starting bilinear that both original profile sites be within $C R_*$ of its placement. This is meant after expanding the linear functional of the two profiles, before evaluating them. No assertion is made that the trajectory or the numerical transfer matrices depend only on the links near that placement.

Indeed before the pair joins in (7), each singleton keeps the assigned ancestor of its original root. The coefficient in the upward pass descends from an ancestor of the joining anchor. A parent or any of its descendants lies within $C/m_s$ in physical distance of that parent at $s$. Repeated projections at the anchor do not move it. In a representation with reanchoring choices, each change is controlled by the joined diameter and at most $C(1+N)$ such changes occur. If a required starting position is outside the indicated neighborhood, some joining, cover change or raw chain at a level $s\ge r$ has diameter at least $c m_s R_* /(1+N)$ in its site units. A reserved cover unit thus gives at least
$$
            \exp\{-c m_r R_* /((1+N)b_N)\}                         \tag{13}
$$
as a small factor, or the stronger raw chain tail. Constants from fixing the witnessing step are polynomial in $M$. To see this without a regularity condition on the local profile, fix the positions, lose the improvement of (4) if necessary, and use the ordinary two-power bound (5) and the per-position linear products with the finite joining count. Even summing all original sites, output anchors and possible witnesses costs at most $M^C$ before (13). To estimate a long cover at one specified step use the spare output reserve there and continue with the ordinary smaller reserve. The same proof works for terms with the new bilinear used in another connected coefficient at fixed degree. Thus the cutoff of the **coefficient** to this neighborhood changes every claimed bound by errors smaller than all mesh powers.

For the scalar exponent keep the types (3) of the comparison only through arrival at $r$. Below $r$ the contribution of (9) sums to at most
$$
        C M^{o(1)} a\sum_{t\le s<r} m_s^4 m_r/m_s
                      \le M^{o(1)} a m_r^4 .                       \tag{14}
$$
The other types in (3) have the same upper bound by (5). The loss in identifying $S$ with $L$ on these terms is at most $a m_r M^{o(1)}$ by restoration at $t$. Here there is at most one physical occurrence and no scalar of odd parity. The surviving scalar choices at levels $s\ge r$ can be restricted to $C R_*$ from their extraction anchors by (13), following all their label records. This proves the local version. With the main stop it costs just $a M^{o(1)}$. For $m_r\ge M^\kappa$ at first crossing, $m_r\le M^{\kappa+o(1)}$ and (14) costs $a^{1-4\kappa-o(1)}$. The nonscalar estimates below $r$, including (12), then use $a m_r$ in place of $a$ for the uniform mixed gain when the corrected pair occurs. In (5) the original upper bound still holds on larger sets. This proves the stated power variant and accounts for all level-dependent choices.
