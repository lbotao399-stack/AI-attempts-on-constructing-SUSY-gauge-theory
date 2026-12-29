# Same-chirality clover pairs and the raw incidence on their local correction

**Result.** At fixed selected period and observing level, two centered chiral curvature–gluino rows of the same chirality obey the single-row subpower bound on the original history, even for coincident supports. The same bound holds for the pair with its prescribed local correction in the charge-equivariant Products scheme. Changing the retained output from centered to raw costs at most $C_\epsilon M^{-1+\epsilon}$ in this norm. A stronger intermediate estimate puts the absolute value **inside the fine site and color sum** for the single raw hit on the local two-letter correction.

The centered estimate is already in Variation (1). Joint (6)–(7) already bound the two singleton incidences. Here a direct polarization proof uses only Retained (1) and the one-row readings of Paired (2) for the singleton product. For the local correction, Joint lines 354–364 and Bilinear lines 158–166 give a direct counting cost $M^{1/2+\epsilon}$ for one incidence. Section 4 replaces that cost by $M^{-1+\epsilon}$ before projection. Single (2) and Raw already obtain a one-power saving for their own lists and observations. Single lines 329–332 explicitly limit path-dependent tests. The estimate here allows a bounded multiplier on the entire old history in the stated two-label problem.

All named references below are keyed by [SOURCES.tsv](SOURCES.tsv) at public commit `efbafbcb5022c49b38caa9f1a00ebfb419678dd5`. The final four entries record the provenance of suggested arguments. No theorem below depends on the authority of those notes.

## 1. Original source and contact

Keep the selected fitted massless SU(2) adjoint Majorana half-overlap, periodic gauge links, four antiperiodic spin axes, trivial imposed center, the same common schedule and all hypotheses of Paired. Work at cutoff $N$, spacing $a=a_N$, ratio $M=a_0/a$, fixed $d,s$, and a fixed number of extra unscaled centered coordinates. Use
$$
  \mathcal I(g)=\mathcal Z^{-1}\int g(\omega)\,d\mu(\omega).
$$
Here $\mu$ is the unnormalized original link measure times the full conditional laws of the actual auxiliary draws to $s$. The positive number $\mathcal Z$ is the single original vacuum. No conditional vacuum is divided out. Write $T_U$ for the vector of every ordered output coefficient of $U$ with all subsets of slots of the actual $B_s$, including its waves. The norm is the Hilbert norm of that vector **inside** the integral. This dominates total variation after any measurable marginal. Uniformity below is for fixed list bounds, period, output level and prescribed input envelopes. We write $O_\star(M^\alpha)$ for $O_\epsilon(M^{\alpha+\epsilon})$ for every positive $\epsilon$. Use smaller losses in a fixed finite product.

In the paired spin frame each fixed-chirality input is an arbitrary array $x_{v,p}\in\mathbb C^2$ on the six increasing planes at each site. Its actual microscopic row has components
$$
       u_x(v,c)=\sum_{p=1}^6 F_p^c(v)x_{v,p},\qquad
       F_p(v)=\tfrac18\sum_{\text{four oriented leaves}}(U_\square-U_\square^{-1}).
$$
The other chirality is zero. Each $F_p^c$ is real in the basis of Insertions. The numerical coefficients include the physical normalization, in particular $\sqrt a/g$ for the bare insertion, and obey $O_\star(M^{-1/2})$ as in Paired lines 61–75. The summands are evaluated on the same links. The six planes and two spin components are all available. No projection onto a particular current direction is used.

In FE (18) take a bounded odd $V_N\in\mathcal N_{d,N}$ with $\bar w=9/2$ and a contact subset consisting of one weight-three bilinear and any included neutral weight-four labels. Keep the separated observation $W$ and the translation-corrected product of that theorem. Its weight ceiling is $9/2+(3-4)=7/2$. Columns lines 49–80 give the first odd invariant weight and the weight formula. Three gluinos already cost $9/2$. With a single gluino and no curvature the color representation is adjoint, including for its covariant derivatives, and has no singlet. The remaining possibility is exactly one curvature and one gluino with the unique invariant color pairing, no derivative on either or the profiles. FE Table 1 and Line give the full 24 components before taking either chirality.

At the physical start both parts of the contact have the required units. For $c^{(1)}$, FE (18a) and Products (4) have $Q_N=0$, and Products (6) bounds the rooted coefficient by $O_\star(M^{7/2-4})$. Odd parity excludes the number. For $c^{(2)}$, FE lines 548–565 explicitly reuse Breaking (17), with $\omega_N=1$. At $w'=7/2,n'=0$ the physical multiplier in Breaking lines 274–280 is subpower. The two terms are added in $c_N=c_N^{(1)}+c_N^{(2)}$ by FE 565. Each separately obeys the same $O_\star(M^{-1/2})$ physical-start envelope at this ceiling. Paired lines 67–75 retain the actual $1/(h_Nt_N)$ conversion. Projecting the contact onto either charge thus gives a legal row, with a finite numerical combination of the original stencils. The other row can be the matching chirality of the physical Line singleton. For a smooth joint test on fixed compact support, expand on lifted boxes in an absolutely summable Fourier tensor series. Multiplication by each character preserves the bounded site profiles used by Paired. The same diagonal restrictions in the local counterterms preserve the uniform envelope. Any fixed finite seminorm losses are summable by taking sufficiently many derivatives of the original smooth test. We bound this literal term. FE (18) retains its own separated $W$ hypothesis and its error is never taken in an absolute pre-marginal norm here.

## 2. Pointwise polarization using the one-row square

Suppress $\omega$ and write $X(x)=u_x X$ for the centered letter of Words (1). It is complex linear and $X(x)^2=0$ at every rank. The spin partner on coefficients is
$$
 K(a,b)=(-\bar b,\bar a),\quad K^2=-1,\quad K(ix)=-iKx.
$$
The real clover intertwines this operation. Put $q(u)=X(u)X(Ku)$. Then $q(Ku)=q(u)$, while $q(u)q(Ku)=0$ by the adjacent repeated letter. Multiplying by a fixed exterior word on either side preserves these identities.

Let $j$ run over the $2^n$ choices of extra coordinate or partner, and use the same index set for assignments of their *complete* pairs. Write $\bar j$ for the complementary assignment. Let $P_j(u)$ be the signed positive reading of the complete pair of $u$ and the assigned spectator pairs, summed over all complete output-line subsets. Let $p_j$ omit $u$. Write $P(u)=\sum_jP_j(u)$, $p=\sum_jp_j$. The signs of the pairs are their own chiralities. Retained (1) includes the full output sum on each side of each product. For the list $u,Ku$, the two same-side assignments vanish. Of the four choices of individual slots, two vanish and two give the identical word $q(u)$. Cancelling the factor two *on both sides* gives
$$
       \sum_j \|T_{q(u),j}\|^2 = \sum_j P_j(u)P_{\bar j}(u).
$$
In particular $\|T_{q(u),j}\|\le P(u)$, with equality when $n=0$. Nothing requires $p>0$.

For $z=-Ky$, so that $Kz=y$, the ordered algebra identity is
$$
  4 X(x)X(y)=q(x+z)-q(x-z)+i[q(x+iz)-q(x-iz)].
$$
For the positive readings, linearity of the same signed complete-line functional gives
$P(x+v)+P(x-v)=2(P(x)+P(v))$ and $P(iz)=P(z)=P(y)$. Apply the norm triangle inequality and then these equalities. For every single choice of spectator slots,
$$
            \boxed{\ \|T_{xy,j}\|\le P(x)+P(y).\ }                 \tag{1}
$$
This eliminates the rotated rows before integration. Paired (2), first line, on **one** clover and any prescribed subset of fixed coordinates gives $\mathcal I(P(x)+P(y))=O_\star(1)$. One never integrates a positive reading with two arbitrary coincident clovers. The alternating identity applies to the centered word. For uncentered physical letters the fine contact of Graph (4) must be kept.

## 3. Raw incidences of the two singletons

At any two fixed retained indices let $e_x=(u_x C^{-1}B_s^T)_k$, $e_y=(u_y C^{-1}B_s^T)_l$. With the same spectator selection, $T_y$ retains $y$ after deleting $x$, $T_x$ retains $x$ after deleting $y$, and $T_0$ deletes both. Retained (1) with zero and one row yields $\|T_0\|\le p$ and $\|T_y\|^2\le 2pP(y)$. Thus
$$
 \begin{aligned}
 M|e_x|\|T_y\|&\le P(y)+M^2|e_x|^2p,\\
 M^2 |e_x e_y|\|T_0\|&\le \tfrac12 M^2(|e_x|^2+|e_y|^2)p .
 \end{aligned}
$$
Add (1) and the analogous single hit on $y$. The sum of the four nonnegative costs, with one factor of $M$ per hit, is at most
$$
       2(P(x)+P(y))+\tfrac32 M^2 (|e_x|^2+|e_y|^2)p.                 \tag{2}
$$
Paired (2), second line, with a single external label and just the fixed pairs, bounds the integral of each last term by $O_\star(1)$. Both external copies use the same column and draws. These estimates protect the ordered exterior calculation even when its two indices coincide and the alternating double coefficient vanishes.

## 4. A stronger absolute estimate for the local counterterm

Take the actual charge-equivariant Products prescription including the translated numbers. Two identical chiralities have total charge two modulo four. Charge lines 125–139 exclude its numerical two-label scalar. Comparison (1) leaves only a weight-three local bilinear with no profile derivative. Its two letters have the same chirality, which can be either sign. After resolving the finite spin matrices into ordered skew blocks the bare field for each block is
$$
        \sum_{i=(v,c)} b_v \psi_{i,0}\psi_{i,1},
        \qquad M |b_v|\le D,\qquad D=O_\star(1).
$$
The field-order sign relative to the singleton product is fixed in Graph (4). Variation lines 350–364 and Amplitudes (3) give the coefficient bound. In particular $b_v$ is deterministic and independent of color. Keep both mass channels allowed by charge. No estimate on the uncombined numerical scalar for a general neutral pair is used.

Write $f_{i,t}$ for the unit coordinate with spin $t$ in this block, $T_{i,t}$ for its retained ket with the chosen extra coordinates, and $P_{i,t}$ for the corresponding complete positive reading summed over assignments. At fixed history let
$$
       A_t=\sum_i |b_v|P_{i,t},\qquad
       E_k=\sum_i |b_v| M^2 |B_{k i}|^2 .
$$
Here $k$ labels a complete output line, and $B_{k i}$ denotes its real spin-independent coefficient. The actual spin component of $C^{-1}B_s^T$ is zero or $\pm B_{k i}$ since $C^{-1}=\sigma J$ on the chiral block. These are the two distinct inputs needed below.

* **Summed positive reading.** Variation lines 320–326 give $\mathcal I(A_t)=O_\star(1)$. In detail, include the prescribed full lines as extra outputs at strength one. Summing their complete-pair subsets gives exactly the spectator assignment sum. Positivity allows enlargement to all three colors at those fixed sites. At the moving site sum the colors first. The weight $|b_v|$ is then an allowed deterministic weight for a count-two same-chirality bilinear. Its singleton scalar vanishes by charge, while any part meeting a fixed label has summed anchor cost. These are Variation lines 154–210, 253–280 and 339–345. Repetitions of complete lines are allowed by Squares. A separate fixed-site estimate summed over the lattice would lose the needed power.
* **One row of the actual column.** Column (7) gives $M\sum_i |B_{k i}|^2\le R$, with $R=O_\star(1)$ at fixed $s,d$. Indeed the row is the adjoint applied to a unit coordinate, and $M_{s,N}=M/M_{0,s}$. Consequently $E_k\le DR$ at every history. This derivation uses the counting-space operator norm. Alternatively, the entry bound in Column (7) and the $O_d(M^4)$ fine slots give $M\sum_i|B_{ki}|^2\le M\,O_d(M^4)\,O_\star(M^{-5})=O_\star(1)$. It is the absolute linear sum without the positive-reading estimate that would lose a power.

Apply the one-coordinate version of Retained (1) with the same extra labels. It gives $\|T_{i,t}\|^2\le2pP_{i,t}$. Hence for a single incidence
$$
 \boxed{\quad
 M \sum_i |b_v| |B_{k i}| \,\|T_{i,t}\|
 \ \le\ A_t+E_k p .
 \quad}                                                           \tag{3}
$$
Indeed $r\|T_{i,t}\|\le P_{i,t}+r^2 p$ by squaring with $r=M|B_{k i}|$. This argument also covers vanishing readings. The resulting integral is $O_\star(1)$ since $\mathcal I(p)=O_\star(1)$ by Variation. In particular the **absolute** single hit costs $O_\star(M^{-1})$, including at sites coincident with prescribed coordinates. No auxiliary path in $B_s$ has been replaced by an independent variable. For two hits the corresponding bound is
$$
 M^2\sum_i |b_v|\, |B_{ki}B_{li}|\,\|T_0\|\le (E_k+E_l)p/2.         \tag{4}
$$
These estimates accommodate arbitrary bounded history- and site-dependent multipliers of the displayed summands, by domination with their common bound.

For the raw variable on the left, let $r_{ti,k}=(C^{-1}B_s^T)_{it,k}$ with the spin slot of $k$ now specified. Expansion of the ordered two-letter factor gives the one-hit vector and the ordered two-hit coefficient, up to the common source-to-field phase for the remaining centered letters,
$$
 \begin{aligned}
 L_k &=\sum_i b_v(r_{0i,k}T_{i,1}-r_{1i,k}T_{i,0}),\\
 Q_{kl} &=\sum_i b_v(r_{0i,k}r_{1i,l}-r_{1i,k}r_{0i,l})T_0 .
 \end{aligned}
$$
In particular $Q_{kk}=0$. The first sign change moves one odd variable across the first letter, and the second antisymmetrizes the two odd output variables. The factor $1/2$ in the skew form has already been cancelled by the two orders. Bounds (3)–(4) yield the formalized estimate
$$
 \mathcal I(M\|L_k\|+M^2\|Q_{kl}\|)
 \le \mathcal I(A_0)+\mathcal I(A_1)+4DR\,\mathcal I(p).            \tag{5}
$$
The unhit local block itself costs $O_\star(1)$ by Variation (1), or by the partner estimate of §2 on the two coordinate slots followed by the bound on $A_0$.

## 5. Reassembling the old raw coefficient

Transport (1) retains the mixed form $\theta^TC^{-1}B_s^T\zeta'$ and the raw half form, with the same substitution on the occupied polynomial. Joint (3) gives the extra centered–raw cross form if both species occur. First keep the primed copy distinct. Expanding the two ordered physical letters uses zero, one or two mixed factors. Equations (1)–(2) apply to the singleton piece and (3)–(5) to its actual local correction. If the extra coordinates also generate raw incidences, first specify the subset hit. Each such coordinate contributes $O_\star(M^{-5/2})$ by the individual column bound of Column (7). The remaining subset is again a permitted spectator list. Only finitely many subsets and output indices occur at fixed $s,d,n$.

By Contacts (3) the exterior multiplication by the output half-form exponential minus the identity costs $O_\star(M^{-1})$ pointwise. The centered–raw cross form obeys the same bound by the same matrix estimate. The identity term keeps the estimates just obtained. Every other term has at least one power of $M^{-1}$. Identifying the copies is a fixed bounded exterior map by Transport lines 121–131. The center comparison uses the sum of the two output species. Thus, writing $T^{\rm raw}_{12},T^{\rm ctr}_{12}$ in these common output coordinates,
$$
 \mathcal I\|T^{\rm ctr}_{12}\|=O_\star(1),\qquad
 \mathcal I\|T^{\rm raw}_{12}-T^{\rm ctr}_{12}\|=O_\star(M^{-1}).
$$
This holds for the literal pair and for the prescribed charge-two Products pair. The absence of a deterministic number here uses the charge-two prescription including its translated numbers. In uncentered field order the fine term has sign $+\sum_v u_1(v)^TC^{-1}u_2(v)$, while the prescribed nonscalar correction has sign $-O_{12}$. No charge-zero pair estimate is inferred. Keep the positive fine contact in the uncentered field conversion of Graph (4). A standalone uncentered pair with that contact discarded has no such conclusion here. The combined comparison uses a single cutoff at a fixed observing level. It entails no uniform estimate along a moving level or period.

## 6. Mixed equation and raw hit on a separate bilinear

For the literal double hit of Bilinear (6)–(7), put $e=C^{-1}F^T\xi$ and $r=C^{-1}B_s^T\zeta_{\rm r}$. Use one equation coefficient and keep its tag before the raw tag. A local skew block has mixed coefficient
$$
    H_k=\sum_i b_v(e_{i,0}r_{1i,k}-e_{i,1}r_{0i,k}).
$$
The two orders of the odd mixed form agree. In the original units Local lines 68–88 give site size $a^{3/2}$ times a subpower envelope. Therefore $\sum_i |e_{i,t}|^2\le MV$, $V=O_\star(1)$, since there are $O_d(a^{-4})$ sites. By $2uv\le u^2+v^2$ for each product and the same $E_k$,
$$
        M |H_k|\le D(V+R).
$$
The block chirality can differ from the chirality of the two untouched clovers. Applying (1) gives
$\mathcal I(M\|H_k T_{xy,j}\|)\le D(V+R)\mathcal I(P(x)+P(y))$.
There is no support separation between the local multiplier and either clover. This statement is for a designated coefficient of the shift expansion. It does not dispose of other terms of an overlapping higher product.

## 7. Formal scope and residual inputs

The Lean entry point is `XuGap/Sprint13OrderedContact.lean`. It imports the other seven modules in order. The namespace is `XuGap.Sprint13`.

| Module suffix | Checked content |
|---|---|
| CloverPair | Six planes, paired spin action, duplication, four-phase polarization in the ordered algebra |
| Retained | Exact partner square with spectator assignments, positive reading budget, pointwise (1) |
| RawTerms | Zero- and one-row squares, pointwise (2) |
| Original | Actual clover color sum, fine exterior algebra, prescribed coordinates, output subsets, complete-line sums, incidence and Hilbert coefficient |
| HistoryTV | Bochner integrability by domination, single-denominator bounds, bounded multipliers, `Original.centered_tv` and `Original.raw_tv` |
| LocalIncidence | Row energy bound, (3)–(4) and their integrated absolute versions `Original.single_tv` and `Original.double_tv` |
| RawShift | Signed spin entries, remaining letter, `Original.mixed_tv` |
| OrderedContact | Alternating minor, diagonal zero, `Original.ordered_contact_tv` for (5) |

The mathematical instantiation uses $m=6V_s$ output lines, with a fixed order of the two slots on each line. `Original.occupied` takes the original centered matrix element of Words on the fine exterior algebra. The link and auxiliary data vary with the **same** $\omega$. In an application take the fixed coordinate metadata constant over histories. `Original.history` constructs both evaluations from that one functional. `History.Retained` and `Original.CoordinateSquare` state the upstream square identities before the estimates. `IntegralBound` includes integrability, and all TV applications require positive $Z$. The user of these declarations supplies the actual law, its measurability, the square identities, the indicated one-row and color-summed positive readings, and the numerical and column bounds. The proofs above identify these inputs by the pinned original sources. The construction of the physical measure, the derivation of those input theorems from the regulator, the finite exterior assembly of §5 and the asymptotic choices of constants remain mathematical arguments outside Lean.

The absolute raw bounds for the separate local block also work if its two spin slots have opposite charges, by applying (3) to the surviving spin separately and (4) to their two columns. The explicit skew-block Lean formula (5) is for one chiral block.

No estimate for two unhit opposite-chirality clovers at the same subpower price follows. A force row with different normalization, arbitrary additional physical composites, and the pre-marginal absolute size of all FE (18) errors are outside this argument. It gives no individual unrestricted Ward hierarchy or U12 completion. The current criterion and open scope are recorded under Score, Criterion, Open, Ordered, Lift and Completion.
