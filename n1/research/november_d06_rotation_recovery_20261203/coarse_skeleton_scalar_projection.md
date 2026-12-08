# Source-weighted conditional mean on the entire growing raw coarse holonomy skeleton

Issue #300 (D06), PR #303, input 0e694bf5cf11a763b8cdd1c96beaf48c0c969729. Human Renko6626; native ChatGPT Astra parent and astra_measure, independent proof_audit; donor source scope fresh_scope_audit. No Codex. Actual Wilson–Majorana strict-subpole only. This answers a specific retained-mean question for the physical scalar carrier, not the missing conditional interior covariance or the native RG retained field.

## 1. Source and claim

Use the original signed physical AP measure and original tag-free \(q_x^d=\frac12\mathrm{tr}_{x}D^\dagger P_d(DD^\dagger)\) with \(d=\lceil\beta^3\rceil\) of tag_free_scalar_loop_source.md (blob fd8aa019f493e7d961c0c9464f3b481d9f014512 at the input), §1. Its complete read lies in a fine ball of radius \(C d\), real and sup norm \(S_\beta\le C(d+1)\beta\). The polynomial is the original D, no alarm/tag; on the original no-mark event the approximation to the true inverse costs \(C\beta^2e^{-cd/\beta}\). Contractible scalar read is seam invariant, and the native rare signed restoration pays fixed-degree cofactor marks and fixed polynomial source prices. Use PR53 548321c0d44bf166c895ad11d69bf25978425a54, critical_mass_subpole_signed_chessboard.md (blob f2f17d338387bba7ef075c905fcffe116fae9151), (1)–(5), same strict margin \(-b/\beta\le m\le0,\ b<b_{\rm pole},\ \beta=4\log N/K\), fixed \(K>0\). Denote by \(\omega\) normalized original signed gauge functional and by \(\nu_+\) its native positive lift (e.g. physical AP at a fixed admitted tiling); the absolute signed norm is \(\le1+Ce^{-c\beta^2}\) and their difference on every bounded gauge reading is at most \(C e^{-c\beta^2}\) times its sup norm. The latter follows from exact coincidence of unnormalized weights on good, native lifted and original absolute exceptional budgets, and the actual denominator comparison. No signed conditional probability assumed.

On the actual joint growing boxes use \(a=(36\cdot3^n)^{-1},\ P=3^n,\ N=36\cdot3^{2n}\), with compatible native tiling \(L_0\) smallest of \(3^j,2\cdot3^j\) at least \(\sqrt\beta\) as in ternary_cylindrical_alias.md §1. Here \(n\) is sequence index, \(d\) polynomial degree. Fix any \(0<\theta<1\) and put \(\ell=3^{\lfloor\theta n\rfloor}\mid N\). The coarse lattice vertices are \(\ell\mathbb Z^4/N\mathbb Z^4\); each of its positive coordinate links \(e\) has the straight length-\(\ell\) fine path, with retained variable \(V_e\in SU(2)\) the original ordered product of fundamental links. There are \(M=4(N/\ell)^4\) such variables. Write \({\cal F}_\ell=\sigma((V_e)_e)\). This is the entire growing periodic **raw straight-holonomy skeleton** on physical mesh \(a\ell\to0\). It is not a claimed identification with the native nonlinear/noisy RG gauge predictor, generated-action state, or full retained measure. \({\cal F}_\ell\) is fixed independent of all source anchors and auxiliary pivot choices.

Let \(J_0\) be any bounded Borel gauge spectator whose complete read lies in the union of at most \(k\) fine balls of radius \(C_k d\) at arbitrary anchor sites, with \(k\) fixed. For all bounded Borel scalar \(H\) of the entire growing skeleton, let \(\Lambda_\ell(H)\) be the normalized product Haar integral of \(H\) on \(SU(2)^M\). Then
\[
 \left|\omega(J_0 H(V))-\omega(J_0)\Lambda_\ell(H)\right|
 \le C_k\|J_0\|_\infty\|H\|_\infty \,\eta_N,\qquad
 \eta_N=C\left(e^{-c\beta^2}+M\beta^{3/2}e^{-c\ell/\beta^5}\right).
 \tag{1}
\]
Constants independent of the arbitrary anchors, coarse links and read values. This is superpolynomial in \(a\) and \(N^{-1}\), because \(\ell\asymp a^{-\theta},N=a^{-2}/36\). The same formula holds for \(\nu_+\). In particular, \({\cal F}_\ell\) carries superpolynomially little centered conditional mean of the actual gauge-only scalar qpoly, even at engineering normalization \(a^{-3}\). The actual remaining qpoly covariance survives within the conditional fibers rather than in the conditional means.

## 2. Uniform representation contraction on one Haar ball

The preceding haar_ball_wilson_graphs.md §2–4 (blob be4e1b97b58210697fd03a5f1034b26dd486e17d) proves on the original safe auxiliary context the near-product conditional law for any deterministic set \(S\) of links with endpoint separation \(r=\lceil\beta^3\rceil\), \(\delta=c_0/\beta\) small. Each single-link reference probability \(\mu_e\) lies between fixed positive multiples of uniform Haar probability on the radius-\(\delta\) ball about its center. In particular, with \(\lambda_{B,\delta}\) that ball probability and \(v_\delta\asymp\delta^3\) its Haar volume, \(\mu_e\ge\alpha\lambda_{B,\delta}\) and its Haar density \(\le C/v_\delta\). That earlier proof used a fixed irrep contraction; an estimate uniform in *all* irreps is needed for the entire growing graph and arbitrary measurable \(H\).

For the central identity ball \(\lambda_{\delta}\), its convolution multiplier on the SU(2) irrep of highest weight \(j\ge1\) is \(h_j I\) by conjugation invariance and Schur. Write \(k'=j+1\ge2\), and use unit-quaternion angle \(t\in[0,\delta]\) with ball density proportional to \(\sin^2 t\). The normalized character is
\[
 f_j(t)=\frac1{k'}\sum_{v=0}^{j}\cos((j-2v)t)
       =\frac{\sin(k' t)}{k'\sin t}.
\]
Its global absolute value is at most 1. If \(k'\delta\le1\), all the cosines are positive, and \(1-\cos x\ge x^2/4\) on \(|x|\le1\). The exact mean squared weight is \(j(j+2)/3\ge1\). A fixed fraction of ball mass lies on \(\delta/2\le t\le\delta\) (use \(\frac12t\le\sin t\le t\) for \(\delta\le1/10\)), so \(1-h_j\ge c\delta^2\).

If \(k'\delta>1\), on this annulus \(k't\ge1/2\). For \(x\in[1/2,\pi/2]\) the sinc is decreasing, and beyond \(\pi/2\), \(|\sin x|/x\le2/\pi\). Thus \(|\mathrm{sinc}(x)|\le31/32\) for every \(x\ge1/2\), using the alternating Taylor upper \(1-1/24+1/1920<31/32\). Since \(t/\sin t\le600/599\) for \(t\le1/10\), on the annulus
\[
 |f_j(t)|\le(31/32)(600/599)<49/50.
\]
Elsewhere use \(|f_j|\le1\). Thus \(|h_j|\le1-c\) in this regime. Combining both yields the uniform bound
\[
 \sup_{j\ge1}|h_j|\le1-c\delta^2.                     \tag{2}
\]
This elementary character bound does not assume a spectral gap of physical transfer dynamics.

By Peter–Weyl the operator norm of convolution by the centered ball on \(L^2_0(SU(2),dU)\) is at most \(1-c\delta^2\), where \(L^2_0\) means Haar-mean-zero. Translation of the ball, deterministic group factors, and inversion are Haar isometries; any probability convolution is an \(L^2\) contraction, preserving constants. The decomposition \(\mu_e=\alpha\lambda_{B,\delta}+(1-\alpha)\widetilde\mu_e\) therefore gives contraction \(1-c'\delta^2\) for its convolution on \(L^2_0\), uniformly all centers and reference contexts. The first normalized reference density \(\rho\le C/v_\delta\) has \(\|\rho-1\|_2\le C\delta^{-3/2}\), using \(\int\rho=1\). For a segment with \(m_e\) independently integrated private selected links and all other matrices fixed, distributions of the ordered products evolve by probability convolution and left/right translations, in the actual order. Thus its resulting Haar-density difference has
\[
 \|\rho_{\operatorname{Hol}}-1\|_{1}
 \le\|\rho_{\operatorname{Hol}}-1\|_{2}
 \le C\delta^{-3/2}(1-c'\delta^2)^{m_e-1}
 \le C\beta^{3/2}\exp(-c'' m_e/\beta^2).             \tag{3}
\]
Inversions of selected factors preserve this estimate. Unlike fixed-matrix-coefficient bounds, (3) is an actual total variation norm receipt independent of Fourier degree and of the number of graph variables.

## 3. Simultaneous deterministic choice and the original signed context

For each positive coarse edge use its middle half, at fine coordinate parameter between \(\ell/4\) and \(3\ell/4\), rounded inward by O(1). The endpoint sets of links in different middle halves have mutual periodic fine lattice distance \(\ge\ell/4-O(1)\): if the axes differ, the other segment fixes the interior-coordinate residue of this segment at a multiple of \(\ell\); distinct parallel lines have transverse separation at least \(\ell\); consecutive collinear segments middle halves have distance at least \(\ell/2-O(1)\). These also hold across the periodic wrap since \(\ell\mid N,\ N/\ell\to\infty\). Inside each half choose at spacing at least \(r+2\), exclude any pivot whose link lies in the spectator's complete read. The intersection of a straight coarse segment with each anchor fine ball of radius \(C_kd\ll\ell\) has length \(O_k(d)\) (including if it wraps). A fixed \(k\) excludes only \(O_k(d/r+1)\) regularly spaced candidates per segment. Hence uniformly every segment retains \(m_e\ge c\ell/r\) pivots for large n, and all their endpoint sets throughout the lattice are mutually r-separated. No plaquette contains two selected links. The total number of pivots is \(\le4N^4\). Every selected link occurs exactly once in its unique coarse path, even for wrap edges. The choices (which may depend on the fixed source anchor roster) never change \(V\) or \({\cal F}_\ell\).

Attach the normalized symmetric auxiliary Haar-ball centers, with original U marginal unchanged, as in strict actual haar_ball_wilson_graphs.md §2: a native good U gives a safe center (original p>0 and gap \(\ge3c/(4\beta)\)); all ball completions at a safe center keep original p>0 and gap \(\ge c/(2\beta)\). Unsafe joint original absolute integral \(\le\epsilon_N Z\). On safe contexts its exact normalized conditional U distribution differs by at most \(C e^{-c\beta^2}\) in total variation from the product of single-link references. This estimate holds for the entire selected set, not a fixed number of paths: the compressed rank \(24|S|\) log determinant error is \(O(|S|^2e^{-cr/\beta})\), paid by \(|S|\le4N^4=\exp(O(\beta))\), and the Wilson gauge action exactly factors. Sign restoration uses the original absolute exceptional mass and never divides by an unsafe conditional Pfaffian.

Within that product, graph edge products use disjoint groups of random factors; all other fine links are fixed. The conditional skeleton law differs from \(M\)-fold Haar in L1 by \(\sum_e\|\rho_{\operatorname{Hol}_e}-1\|_1\), telescoping probabilities. Inserting (3) and \(m_e\ge c\ell/r\) gives the graph total variation error \(C M\beta^{3/2}e^{-c\ell/\beta^5}\). The full spectator \(J_0\) is independent of all selected links, hence fixed within each context; Haar product output is the same independent of this context. Subtract \(\Lambda_\ell(H)\) inside the actual signed integral \(J_0[H(V)-\Lambda_\ell(H)]\). On safe contexts apply the conditional TV estimates and bound their total absolute mass with \(1+\epsilon_N\); on unsafe use the original absolute rare estimate and the sup bounds. This proves (1). The actual positive lift comparison in §1 costs another \(C e^{-c\beta^2}\) times the product sup. It does not introduce an independent gauge measure. Arbitrary bounded measurable \(H\) is allowed even if it depends on every edge of this growing coarse graph or changes with N.

## 4. Actual scalar projection and survival of the interior covariance

On the positive lift \(\nu_+\), against any \(\mathcal F_\ell\)-measurable test \(H\) of sup≤1, (1) and its \(J_0=1\) case imply
\[
 |E_+[(J_0-E_+J_0)H]|\le C_k\eta_N\|J_0\|_\infty .
\]
The conditional L1 dual norm over \({\cal F}_\ell\) (all bounded Borel functions of the finite product of compact groups) and the sup bound on conditional expectation give
\[
 \|E_+[J_0\mid{\cal F}_\ell]-E_+J_0\|_1
       \le C_k\eta_N\|J_0\|_\infty,\quad
 \|E_+[J_0\mid{\cal F}_\ell]-E_+J_0\|_2
       \le C_k\eta_N^{1/2}\|J_0\|_\infty .          \tag{4}
\]
Use \(J_0=q_x^d\) or \(q_x^d q_y^d\), with one or two complete read anchors respectively, arbitrary x,y including coincidence. All bounds uniform in sites on this same fine history. Let \(u_x=E_+[q_x^d|{\cal F}_\ell],m_x=E_+q_x^d\). Then the entire retained-mean covariance is paid:
\[
 |\mathrm{Cov}_+(u_x,u_y)|\le C S_\beta^2\eta_N.
\]
Moreover, by the \(J_0=q_x^d q_y^d\) reading and the exact algebra
\(|u_xu_y-m_xm_y|\le S_\beta(|u_x-m_x|+|u_y-m_y|)\),
\[
 E_+\big|\mathrm{Cov}_+(q_x^d,q_y^d\mid{\cal F}_\ell)
             -\mathrm{Cov}_+(q_x^d,q_y^d)\big|
 \le C S_\beta^2\eta_N.                            \tag{5}
\]
The latter is a genuine scalar-source limitation: conditionally on the **entire growing straight skeleton**, the gauge-only connected covariance remains numerically the original covariance in L1 up to superpoly, not merely after averaging over the retained variables. The estimate does not make the original covariance itself small.

For a fixed smooth compact profile f, \(Q_f=a^4\sum_x f(ax)(q_x^d-m_x)\), apply the uniform one-anchor (4) termwise and Minkowski (NOT a single selection excluding the complete reads of all smeared sites):
\[
 \| E_+[a^{-3}Q_f\mid{\cal F}_\ell]\|_2
 \le C_f a^{-3}S_\beta\eta_N^{1/2}=O_f(a^p)
\]
for each fixed p, since compact counts \(\sum_x a^4 |f(ax)|\le C_f\) uniform growing P. The pair physical angular price \(a^{-2}\sum_h\) on compact relative support costs at most \(O(a^{-6})\); every error in (4)–(5), translated centers and native signed restoration is still superpoly. In particular, the matched ternary difference of actual C_N from ternary_cylindrical_alias.md can be written as that of averaged conditional interior covariances on this skeleton, to paid superpoly error. The far anisotropic estimate for those conditional covariances remains exactly as hard as before; no sign or a-power cancellation follows.

## 5. Original fixed-degree mass marks with the growing graph

The same source-weighted factorization holds for every fixed roster of original undivided independent local additive mass marks, not only their gauge qpoly product. On the native good event the complete normalized relative Berezin coefficient is the finite Wick polynomial of the full inverse, including every repeated-site contraction and direct crossed loop. Substitute \(D^\dagger P_d(DD^\dagger)\) in **every** entry: on good operator norm error \(\le C\beta^2e^{-cd/\beta}\), the full approximating polynomial has sup bounded by a fixed power of \(\beta\), and its complete link reads are contained in the union of at most k fixed-anchor balls of radius O(d) (each entry is a path of range≤2d+1 from an anchor; no dropping contacts or joins). The native original degree-\(2k\) comass and bounded polynomial price pay both off-good terms. Consequently the actual original marked expectation against any bounded \(H(V)\) differs by superpoly from that approximant and by (1) factors into its original marked expectation times \(\Lambda_\ell(H)\), to superpoly absolute error. Constant k is essential. For all fixed local mass source derivatives of the normalized expectation of \(H\) (held fixed, independent of mass variations), the quotient derivative at the original mass has the corresponding cancellation by the exact lower-order normalization recursion (vacuum denominator positive); polynomial engineering prices and compact smearing are paid. This is not a finite-amplitude extensive complex source partition bound or a claim for unrelated critical masses. The same growing coarse dictionary cannot alone detect these complete fixed-order physical mass responses.

## Scope and next missing estimate

This is a source-weighted actual conditional-mean supplier, not a new proof of R74 bare graph rotation. We have specified exactly one coarse dictionary (raw straight products), whose physical mesh shrinks while lengths in fine units grow polynomially; its **whole** sigma-field fails to retain the even scalar covariance. A proof using it as the only inherited source-carrying state and assuming internal conditional covariance negligible would therefore need to prove the original physical covariance vanishes, not obtain it merely from this retained-mean estimate. No assertion of a lower bound on physical scalar covariance, no counterexample to the actual full native RG, no new G register entry. The native retained gauge predictor includes different variables and generated interactions; no comparison to \({\cal F}_\ell\) has been established. Need the actual source-weighted conditional interior angular cancellation or another physically renormalized retained state with quantitative covariance control, followed by tuned/full D06. No score changes.

