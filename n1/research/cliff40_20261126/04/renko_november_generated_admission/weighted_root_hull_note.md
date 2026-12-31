# Actual quadratic source hull and the first unresolved mass susceptibility

Issue #138 / `cliff40-04`, Wilson–Majorana C15. Local research only, 2026-12-02. Human operator on the live Issue: Renko6626. Author: OpenAI Codex in the requested independent research chat; a separate `gpt-6.1-sol` agent contributed mathematical checking and the mass-sign correction. No external review, score change, repository write, or task acceptance is claimed.

Input: `lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory` PR #274, immutable head **`27703e60f87b0c81f45105b621154eae2a89afbb`**. The source of the existing finite-window theorem is `n1/research/cliff40_20261126/04/renko_november_generated_admission/centered_physical_source_reference.md` at that head (below, **Centered**). This note does not re-prove its finite-window comparison or sextic lower.

## Result and exact scope

1. At the actual first bare elementary $L=3$ step and $V=I$, the reference-subtracted **complete quadratic canonical source sector** has a volume-independent exponentially weighted row and column bound $O(\sigma^2)=O(\log\beta/\beta)$. The same rate pays a sum over **every anchor lying in the chosen source hull**, with the original source radii, if the original geometric parameters satisfy the explicit inequality (12) below. This improves a fixed external window to all source partners and all anchors at degree two.
2. For the original commuting local mass sources, at degree two in those marks the only additional term is an explicitly identified actual scalar covariance. Under the same geometric condition (12), its native source-hull seminorm is, up to an already proved $O(\sigma^2)$ error, **equal in order of magnitude to the unknown mass-source remainder seminorm**. This is a necessary-and-sufficient supplier at this degree, not just a convenient stronger hypothesis.
3. This does **not** establish the complete all-degree root hull, true determining gauge-read supports, or a common complex gauge germ. No decay estimate for the missing scalar covariance under the actual tagged law is proved here. In particular this note supplies no actual physical counterexample to the desired full theorem.

The real conditional law, complete tags, same mass, thermal signs, and denominator are precisely those of Centered (1)–(2). The fine source slots are all twelve canonical spin-colour coordinates at every fine site; retained slots are all twelve at every coarse site. The local mass insertions are the actual ones in Centered (9), not auxiliary scalar surrogates. We keep the full conditional integral over the entire lattice. The hypotheses are fixed $J,L',p>0$, bare incoming $W=0$, every eligible period with the source collars and AP arithmetic, and every admitted signed mass $|m|\le\gamma=1/108$, including $m=m(\beta)$. Constants are independent of the period and mass. The restriction $V=I$ is essential to the quadratic mean-drift argument used here.

## Source inputs checked

- **Centered**, §§1–2, gives the actual same-law RMS $\sigma^2=\sup_X E_{\nu_I}\epsilon_X^2$, its $O(\log\beta/\beta)$ bound, global colour symmetry, and the exact nonnormal identity used below. Its §5 fixes the mass differentiation convention and unchanged denominator.
- PR #208 at **`3cae3ae77c5606b1be91e309bfd443b83778d612`**, `n1/research/cliff40_20261126/09/actual_local_rms_bridge.md`, §§2,5,7: the local path and hopping defect estimates, the actual fixed-flat entropy bound, and real compact cell Combes–Thomas estimate. Section 5 itself gave a first-order $O(\sigma)$ endpoint estimate; it is not the second-order theorem proved here.
- W5 at **`a901387556ac578738baa8c5e0c5360bcc865656`**, `n1/research/october_route_20261125/w5_soul_step/conditional_measure/operator/open_covariance_supplier.md`, (11)–(14), (27)–(28): original Majorana exponent, complete contacts and bare inverse geometry. Its preconditional determining supports are not asserted to survive the conditional gauge integral automatically.
- Original October at **`3456e5e75cf8d4cd558955a5c7638fba2d68f464`**, `yang-mills-group/OpenAI-YM-20261028/YM/Lattice/Support.lean`, definitions `halo`, `covers`, `coverNumber` (lines 43–71): connectedness is of the full union of native max-distance balls, explicitly *not* of the set of centres. This permits the $1/B$ price in (11).
- PR #93 at **`0990c20ef270141628cdc9ca697c9189cbf3075d`**, `n1/research/intrinsic_covariance_20261125/local_mass_sources.md`, (2)–(3), lines 69–94: the source is $\delta_y\lambda_y^TC\lambda_y/2$, with the zero-shift denominator retained.
- PR #274 at the input head, `reset_mobius_forward_moment.md`, §§2–4: an actual complete determining-support result additionally needs normalized mixed score responses and a zero-free common reset germ. These requirements are not furnished by (10) below.

## 1. Deterministic block envelopes with the actual local RMS

Use coarse cells $X,Y$ and periodic nearest-neighbour cell distance $d_1$. This dominates native max distance. A fine cell has $12L^4$ slots. Put
\[
u=\gamma^{-1},\quad \ell=2(L-1),\quad
\alpha=\log(1+\gamma/16),\quad
k_{XY}=2u e^{-\alpha d_1(X,Y)}.
\tag{1}
\]
For every actual compact sliced field and the replica, the real inverse satisfies $\|R_{XY}\|\le k_{XY}$. This follows by conjugating the matrix by $e^{\alpha d_1(\cdot,Y)}$: the within-cell Gram does not move, and the eight Wilson shifts change by operator norm at most $8(e^\alpha-1)=\gamma/2$. The uniform inverse bound becomes (2u). It includes the unchanged AP signs.

For a nonnegative block envelope define its weighted Schur norm as the maximum of its row and column sums with weight $e^{a d_1(X,Y)}$. For $0\le a<\alpha$,
\[
\|k\|_a\le K_a=2u\left(\frac{1+e^{-(\alpha-a)}}{1-e^{-(\alpha-a)}}\right)^4.
\tag{2}
\]
The torus sum is bounded by the integer-lattice sum. Products of envelopes obey $\|FG\|_a\le\|F\|_a\|G\|_a$, by the triangle inequality for $d_1$ and nonnegative summation.

Write $\Delta Q=Q-Q_0$, $D=M-M_0$. The original path bound gives
\[
\|(\Delta Q)_{XX}\|\le\ell\epsilon_X,
\qquad \|D_{XY}\|\le c_{XY}\epsilon_X,
\tag{3}
\]
where $c$ is a symmetric nonnegative range-one envelope with row and column sums at most $16+2\ell$. One can take eight units on the diagonal from the internal parts of the eight Wilson shifts, one for each of the eight neighbouring cells, and $2\ell$ on the diagonal for the Gram difference. Each shift can split a cell row into an internal and crossing part. Thus
\[
\|c\|_a\le c_a=e^a(16+2\ell).
\tag{4}
\]
This is an envelope for norms of blocks, not an assertion that a random matrix operator norm is small.

At $V=I$, constant colour conjugation preserves each tagged scalar law and the forest slice. For an oriented adjoint link or path $O\in SO(3)$, $EO=(E\operatorname{tr}O/3)I$ and $3-\operatorname{tr}O=\|I-O\|^2$. Telescoping the path of length at most $\ell$ gives
\[
\|E\Delta Q\|_a\le a_Q\sigma^2,\quad a_Q=\ell^2/3;
\qquad \|ED\|_a\le m_a\sigma^2,
\quad m_a=e^a(16/3+5\ell^2/3).
\tag{5}
\]
For the Gram term expand $Q^TQ-Q_0^TQ_0=\Delta Q^TQ_0+Q_0^T\Delta Q+\Delta Q^T\Delta Q$. The first two terms cost $2a_Q\sigma^2$, and the last, within each cell, costs $\ell^2E\epsilon_X^2$. For Wilson blocks use $16/3$, rather than the $8/3$ operator-norm constant, because the block-row envelope counts both pieces of each shift. Multiplying all terms by $e^a$ is conservative.

## 2. A second-order weighted mean bound, without spatial independence

Define $N x=(x,Qx)$, $N_0x=(x,Q_0x)$, $A=N-N_0$, and $Z=NRN^T$. Both $N,N_0$ are within-cell with norm at most $\sqrt2$. The following is the exact identity of Centered (5):
\[
\begin{aligned}
Z-Z_0={}&AR_0N_0^T+N_0R_0A^T-N_0R_0DR_0N_0^T\\
&+(A-N_0R_0D)R(A^T-DR_0N_0^T).
\end{aligned}\tag{6}
\]
No transpose of the nonnormal resolvent is silently substituted in the last line.

The first line after expectation is bounded in weighted Schur norm by

$(2\sqrt2 a_QK_a+2m_aK_a^2)\sigma^2$.

For the last line, expand only the two parentheses into their block products. Each summand contains exactly two local defects, with all other factors bounded by deterministic $k$, $c$, or the local $\sqrt2$ envelope. For any two defect cells, including the same cell,
\[
E(\epsilon_X\epsilon_Y)\le
(E\epsilon_X^2E\epsilon_Y^2)^{1/2}\le\sigma^2.
\tag{7}
\]
This estimate remains valid although the intervening $R$ and both defects are correlated; $R$ has already been bounded pointwise by $k$. Sum the resulting deterministic convolutions. It follows that
\[
\boxed{\|EZ-Z_0\|_a\le C_a\sigma^2,\qquad
C_a=2\sqrt2 a_QK_a+2m_aK_a^2+
K_a(\ell+\sqrt2 K_ac_a)^2.}
\tag{8}
\]
Here and below a matrix's norm means the same weighted block row/column norm applied to its block operator norms. The bound controls $E Z-Z_0$, not $E\|Z-Z_0\|_a$. The latter would not follow from this argument. Every sum is finite on the torus, and all majorants above are volume-independent.

Extract the top-left, top-right, and bottom-right blocks of $Z$ for $R,RQ^T,QRQ^T$. The physical matrix is
\[
S=\begin{pmatrix}-RC_f^{-1}&\sqrt L RQ^T\\
-(\sqrt L RQ^T)^T&-LC_c(I-QRQ^T)\end{pmatrix}.
\]
The direct coarse contact cancels in the difference. Charge matrices are local norm-one signed permutations. Transposition exchanges row and column estimates, both already controlled. Hence
\[
\|ES-S_0\|_a\le C^S_a\sigma^2,
\qquad C^S_a=(1+2\sqrt L+L)C_a.
\tag{9}
\]
At exterior degree two, define $F$ by $[\log P-\log P_0]_2=\Theta^TF\Theta/2$. It is exactly $E_gG_g^T(ES-S_0)G_g$. The rotations are cell-local orthogonal matrices. They contract every block envelope, so
\[
\boxed{\|F\|_a\le C^S_a\sigma^2.}\tag{10}
\]
No factorization of a Haar average is used. Equations (8)–(10) prove the all-partner bound at unchanged $h,\rho$ after the fixed per-cell coefficient count below.

## 3. Paying every source-hull anchor in the native geometry

Choose once, independently of the gauge field, a shortest NN cell path $\Gamma_{XY}$ for each cell pair; reverse it for the reversed pair. For equal endpoints use a singleton. Every canonical quadratic coefficient between these cells is assigned this source hull. With the exact native cover definition and integer $B\ge1$, select centres along the path every $B$ steps and include its last endpoint. The corresponding $B$-balls cover the path and overlap, so their full union is connected. Thus
\[
\operatorname{coverNumber}(B,\Gamma_{XY})\le 1+\lceil d_1(X,Y)/B\rceil
\le2+d_1(X,Y)/B,
\quad \operatorname{diam}(\Gamma_{XY})\le d_1(X,Y).
\tag{11}
\]
The formula includes a conservative extra ball at zero distance. It remains valid for winding periodic shortest paths.

Let the original nonnegative cover and diameter prices be $\kappa,\mu$. This proof applies to them when
\[
\boxed{\kappa/B+\mu<a<\alpha.}\tag{12}
\]
No geometric exponent or physical source radius is changed to enforce this condition. If the actual parameters do not satisfy it, (10) remains true and the following particular payment is unavailable.

Set $\delta=a-\kappa/B-\mu>0$, $V_\delta=((1+e^{-\delta})/(1-e^{-\delta}))^4$, and let $w_*$ be the finite, period-independent supremum of the **original** individual $h_i,\rho_i$. There are $D_c=12(L^4+1)$ joint slots per cell. For the full original coefficient norm of quadratic terms, the overcount $D_c^2w_*^2\|F_{XY}\|$ bounds all entries between the two cells, including equal endpoints.

For each anchor $o$, $o\in\Gamma_{XY}$ implies $d_1(X,o)\le d_1(X,Y)$. Using (10),
\[
\begin{aligned}
&\sup_o\sum_{X,Y:o\in\Gamma_{XY}}
 e^{\kappa\operatorname{coverNumber}(B,\Gamma_{XY})+
 \mu\operatorname{diam}(\Gamma_{XY})}
 D_c^2w_*^2\|F_{XY}\|\\
&\hspace{8mm}\le
\boxed{D_c^2w_*^2e^{2\kappa}V_\delta C^S_a\sigma^2.}
\end{aligned}\tag{13}
\]
Indeed, pull $e^{-\delta d_1(X,o)}$ out of the $Y$-row sum weighted by $e^{a d_1(X,Y)}$, and then sum $X$. This pays the anchor sum, not only an endpoint-root supremum. Counting ordered pairs only overestimates canonical coefficients.

The hull here records **source locations and connecting geometry**. The averaged coefficient can still read distant coarse gauge variables through $\nu_V$. We do not declare `LocalOn Γ`, `UsesFinal Γ`, or a supported analytic receipt. Treating (13) as one would erase the main C15 obligation.

## 4. The actual first unsupplied quantity already appears in mass degree two

Keep the scalar mass moment with the original zero-shift denominator,
\[
\mathcal M(\delta)=
\left.\prod_y e^{-\delta_yD_y}P(\eta,\chi)\right|_{\eta=\chi=0},
\quad D_y=\sum_{i<j\text{ at }y} C_{ij}\partial_{\eta_i}\partial_{\eta_j}.
\tag{14}
\]
The six disjoint $C$-pairs have absolute coefficient one. Derivatives are left derivatives, with the rightmost acting first. Since $\partial_i\partial_j(\eta_i\eta_j)=-1$, the one-mark amplitude is
\[
q_y=\sum_{i<j\text{ at }y}C_{ij}T_{ij}
=\tfrac12\operatorname{Tr}(P_yR),\qquad T=-RC_f^{-1}.
\tag{15}
\]
For arbitrary $y,z$, define
\[
b_{yz}(T)=\sum_{i<j\text{ at }y\atop k<l\text{ at }z}
C_{ij}C_{kl}(-T_{ik}T_{jl}+T_{il}T_{jk}).
\tag{16}
\]
The Wick/Pfaffian identity, including overlapping indices, gives exactly
\[
\boxed{\left.\partial_{\delta_y}\partial_{\delta_z}\log\mathcal M\right|_0
=\operatorname{Cov}_{\nu_I}(q_y,q_z)+E_{\nu_I}b_{yz}(T).}
\tag{17}
\]
Covariance is bilinear, with no complex conjugate. For $y\ne z$ the Taylor coefficient equals (17); for $y=z$ it is half (17). The diagonal formula retains the repeated-pair and saturation cancellations. The source is colour invariant, so $q_y,b_{yz}$ are invariant under the full root-fixed Haar action and (17) uses that same physical projection. It cannot discard the scalar covariance.

For the deterministic replica reference $\mathcal M_0$, its Hessian is just $b_{yz}(T_0)$. Thus the actual relative Hessian is
\[
C_{yz}+E_{yz},\qquad C_{yz}=\operatorname{Cov}_{\nu_I}(q_y,q_z),
\quad E_{yz}=E b_{yz}(T)-b_{yz}(T_0).
\tag{18}
\]

The exchange error $E_{yz}$ is already summable at order $\sigma^2$. Here is an explicit bound, rather than a separate mixing assumption. From $R-R_0=-RDR_0$, the block RMS of $\Delta T$ is bounded by $\sigma d_{XY}$, where $d=kck$ and $\|d\|_a\le D_a:=K_a^2c_a$. A deterministic nonnegative envelope $m_{XY}$ for 
$\|E\Delta T_{XY}\|/\sigma^2$
is furnished by the proof of (8), with $\|m\|_a\le C_a$. The transpose-skew identity of $T$ permits replacing this envelope by $\min(m_{XY},m_{YX})$: the actual block norms agree under transpose. This makes the envelope symmetric without increasing either row or column bound.

For a product of two cross entries, expanding $T=T_0+\Delta T$ gives the bound
$\sigma^2(2k_{XY}m_{XY}+d_{XY}^2)$.
There are at most $6\cdot6\cdot2=72$ terms in (16). Since $k_{XY}\le k_0=2u$,
\[
\sup_y\sum_z e^{a d_1(X_y,X_z)}|E_{yz}|
\le E_a\sigma^2,
\quad E_a=72L^4(2k_0C_a+D_a^2).
\tag{19}
\]
The $L^4$ counts fine sites per target cell. This includes $y=z$. The proof needs no covariance decay between defects: both exchanged propagators connect the two mass sites.

Let $\tau_y$ be the original mass-source weights, $\tau_*<\infty$ their period-independent supremum. For a symmetric Hessian array $H$, define its physical degree-two source-hull seminorm by summing over unordered fine-site pairs $y\le z$, at every hit anchor,
\[
\mathcal H(H)=\sup_o\sum_{y\le z:o\in\Gamma_{X_yX_z}}
\frac{\tau_y\tau_z}{1+\mathbf1_{y=z}}
e^{\kappa\operatorname{coverNumber}(B,\Gamma)+\mu\operatorname{diam}(\Gamma)}
|H_{yz}|.
\tag{20}
\]
The denominator in this definition is a **Taylor factorial**, not a change in the physical normalizer. The root-movement proof of (13), now counting at most $L^4$ source sites per starting cell, yields
\[
\mathcal H(E)\le\tau_*^2 L^4e^{2\kappa}V_\delta E_a\sigma^2=:B_a\sigma^2.
\tag{21}
\]
Consequently the triangle inequality and its reverse imply the quantitative equivalence
\[
\boxed{|\mathcal H(C+E)-\mathcal H(C)|\le B_a\sigma^2.}\tag{22}
\]
All objects in (22) are defined using the **actual** law. Under (12), a period-uniform $O(\sigma^2)$ relative mass-degree-two hull exists if and only if the same estimate holds for $\mathcal H(C)$. Equations (18)–(22) isolate the smallest new analytic supplier for this physical sector. The available RMS inputs bound each covariance but do not bound this sum.

The first mass derivative is already controlled: from (15), 
$|Eq_y-q_y(T_0)|\le6C_a\sigma^2$.
Its singleton root count is finite, with original mass weights. No zero-free mass polydisc is needed for these fixed formal Taylor coefficients. An all-degree analytic mass logarithm would additionally require the appropriate zero-free and convergence estimate.

## 5. Why the whole hierarchy does not follow yet

For four canonical slots $1<2<3<4$, comparison with the true mean-kernel reference $P_\mu$ has equal degree-two coefficients. Hence exactly
\[
[\Theta_{1234}](\log P-\log P_\mu)=E_g\{
\operatorname{Cov}(s^g_{12},s^g_{34})-
\operatorname{Cov}(s^g_{13},s^g_{24})+
\operatorname{Cov}(s^g_{14},s^g_{23})\}.
\tag{23}
\]
The same $g$ is present in all factors. Local inverse decay controls the lengths of the two pairs; it does not control their separation when both pairs are short. Independent fine-site Haar rotations leave local colour singlets invariant. Equation (17) is a physical, gauge-invariant example of the surviving channel. A bound on the oriented sum in (23) is the exact canonical quartic supplier; bounding each pair covariance separately is sufficient but stronger.

For clarity, there is a simple **abstract nonimplication**, not a Wilson posterior counterexample. Choose a bounded common mean-zero scalar $\xi$ and local invariant even bilinears $b_x$. Then 
$P=e^{A_0}E e^{\sigma\xi\sum_xb_x}$
has completely onsite underlying kernels, uniform deterministic-vector RMS $O(\sigma)$, and zero first mean drift. For a symmetric sign $\xi$, 
$\log P-A_0=\log\cosh(\sigma\sum_x b_x)$,
whose separated degree-four coefficients are $\sigma^2b_xb_y$. The unweighted root sum is proportional to volume. This identifies the missing assumption in an inference from RMS/locality; it says nothing about whether the actual tagged Wilson law has such long-range correlations.

Even paying (22) is not an all-degree proof: higher source degrees introduce higher connected scalar kernel cumulants and reference Haar decorations. Their spatial tree sums and their growth with degree must be controlled at the original $h,\rho,\tau$. The existing source-site graph theorem gives a conditional route with explicit radius admissions; its admissions are not proved for all original radii. Complete determining gauge reads further require actual normalized mixed score bounds and a common complex denominator germ. None is supplied by replacing a scalar law with independent cells or by inflating or shrinking the physical radii.

## Verification and remaining work

The companion `verify_root_hull_algebra.py` checks the mass Taylor signs, distinct/coincident contacts, covariance decomposition with a single denominator, colour-invariant contractions, a local-kernel RMS nonimplication fixture, and periodic geometric-series/anchor payments using exact rational arithmetic. It uses all twelve fine slots at each of two sites and the stipulated $C=\sigma_1\otimes\varepsilon\otimes I_3$. These are finite algebra controls, **not a simulation or proof of mixing for the physical posterior**. The analytic inequalities and all-period quantifiers are the written proof above.

Actual command from this chat's workspace: `python -I -B outputs/verify_root_hull_algebra.py`. Exit 0: 179 mass/sign/contact/denominator/colour checks, 1,894 periodic-geometry and anchor checks, four abstract RMS nonimplication checks. The positive finite law has common denominator 12; a separate signed finite law has common denominator −2 and checks algebra only. No positivity estimate is inferred for that signed fixture.

No Lean compiler was found in the checked executable path/tool directories. **Lean: NOT RUN; no Lean PASS claim.** This note introduces no Lean axioms or placeholder formalization.

A second, fresh `gpt-6.1-sol` agent independently reviewed the complete written argument (8)–(22), including the weighted nonnormal remainder, the original cover definition, both anchor counts, the mass derivative signs and saturation cancellation, and the necessary-and-sufficient seminorm statement. It found those claims valid at their stated scope and requested the explicit propagation of condition (12) into the mass result; that clarification is incorporated. The reviewer independently executed the companion verifier with the same counts and exit 0. This is an internal AI written-proof and finite-algebra review, not external human refereeing or Lean verification.

Immutable source links: [Centered](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/27703e60f87b0c81f45105b621154eae2a89afbb/n1/research/cliff40_20261126/04/renko_november_generated_admission/centered_physical_source_reference.md), [actual RMS bridge](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/3cae3ae77c5606b1be91e309bfd443b83778d612/n1/research/cliff40_20261126/09/actual_local_rms_bridge.md), [physical source identity](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a901387556ac578738baa8c5e0c5360bcc865656/n1/research/october_route_20261125/w5_soul_step/conditional_measure/operator/open_covariance_supplier.md), [native cover definition](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Lattice/Support.lean#L43-L71), [original mass convention](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/0990c20ef270141628cdc9ca697c9189cbf3075d/n1/research/intrinsic_covariance_20261125/local_mass_sources.md#L69-L94).

The next actual calculation is a bound for $\mathcal H(\operatorname{Cov}_{\nu_I}(\tfrac12\operatorname{Tr}P_yR,\tfrac12\operatorname{Tr}P_zR))$ with the same original mass and tags. It is a narrower target than the complete hierarchy. For C15 admission one must additionally restore the common gauge germ, true determining supports, later incoming interactions, and the changing calendar. The current work does not close those obligations.
