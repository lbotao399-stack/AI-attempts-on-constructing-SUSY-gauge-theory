# A nonquadratic canonical source reference at the original radii

Issue #138, task cliff40-04, Wilson–Majorana C15. Input is PR #274 at `0a5c1507914a5cb185e5987fb022e9cd8f1ad7be`. The issue owner is Renko6626. This is a local research packet by OpenAI Codex, with independent AI scope review recorded below.

## Result

On the first elementary bare $L=3$ step, the joint Haar projection of the **flat replica** source exponential approximates the actual normalized moment polynomial and its connected logarithm at $V=I$ to order $O(\log\beta/\beta)$ on every fixed finite window of physical source coordinates. All exterior degrees in that window are included at the original individual radii. For fixed window size and weights the constants are independent of its position, total volume, eligible periods and admitted signed mass. The reference uses only the known deterministic Wilson block at the same mass. Its dependence on the fine sources and retained fermions after projection is nonquadratic.

On *every* globally flat coarse field with arbitrary holonomies, the same rate holds for a reference built from the three exact first moments of the sliced kernels. At $V=I$ the deterministic result removes even these three unknown means. The argument gives a Pfaffian minor estimate at each order on the whole canonical algebra, and explicit window constants for the logarithm. For the actual commuting local mass insertions it covers the full moment polynomial and each fixed Taylor order of the connected logarithm, including coincident and saturated terms. A six-coordinate window exhibits an order-one **actual connected sextic**. Every logarithmic source reference of total degree at most four leaves that coefficient uncompensated at fixed positive physical weights.

Here `window` means a set of *external coordinates on which coefficients are tested*. The conditional integral is over the full original lattice. The constants are displayed as functions of the weights and number of tested coordinates. They do not control the sum over all remote source partners of a root as the volume grows. The next step for C15 still needs that spatial summation with all determining gauge reads, actual later interactions, common gauge-field germs, and changing calendar constants.

## Physical normalization and source pins

Fix the original stage and its geometry parameters $J,L'$, its positive pin penalty $p$, and any eligible period satisfying the source thermal arithmetic and collar conditions. Use $|m|\le\gamma=2/[L^3(L^2-1)]$. The mass may vary with $\beta$. The input contains the original Wilson gauge action and one adjoint Majorana field, antiperiodic in time, with bare incoming $W=0$. On the fixed geometric cell forest write $U$ for the sliced fine field. Write $S_W$ in the RMS bridge convention (sum of the fine plaquette prices). With counting over *every* original tag $k$, product Haar on free edges and the original probability noise normalizers, the body law is
$$
 d\nu_V= Z(V)^{-1}e^{-\beta S_W(U)}f(U)\,
  \mathrm{likelihood}(U,k)\,\mathrm{noise}_\beta(\mathrm{prediction}(U,k),V)\,dU.
$$
Here $f=L^{-6V_c}\operatorname{Pf}(C_f M)/\operatorname{Pf}(C_f)$ in the physical orientation. The constant $Z(V)$ is the integral and tag sum of this expression's numerator. Its strict positivity on this bare window follows from the fluctuation gap and oriented homotopy. This calculation uses no division by the physical fine-field Pfaffian. Multiplying the exact $P$ of (2) back by $Z(V)$, followed by the original coarse Berezin and gauge integrations, retains the signed physical denominator wherever its normalized ratios are defined. The estimates below concern the intermediate conditional law. Any quantitative terminal normalization requires a separate lower bound on that denominator.

Let $g$ denote the collection of independent root-fixed fine Haar rotations, drawn together independently of the scalar slice law. The matrix $G_g$ is the induced real orthogonal action on the joint slots, identity on retained and embedded slots. Use the same $g$ throughout each moment. With columns $\Theta=(\eta,\chi)$, all 12 canonical fine or retained spin-colour components at every site, set
$$
 \begin{aligned}
 M&=D_W+Q^TQ,\quad R=M^{-1},\\
 T&=-R C_f^{-1},\qquad H=\sqrt L\,R Q^T,\qquad
 K=-L C_c(I-Q R Q^T),\\
 S&=\begin{pmatrix}T&H\\-H^T&K\end{pmatrix},\qquad S^g=G_g^T S G_g,\qquad
 A(S)=\tfrac12\Theta^T S\Theta .
 \end{aligned}                                                     \tag{1}
$$
$T,K,S$ are skew for **transpose**, with complex coefficients. The contact, both mixed orientations and the direct coarse term are part of (1). Write $S_0$ for (1) at the replica $U^{\#}(V)$, with the same mass, seam and kernel. Write $\bar S=E_\nu S$, a deterministic *slice* matrix. The physical moment and two reference moments are
$$
 P=E_g E_\nu e^{A(S^g)},\qquad
 P_\mu=E_g e^{A(\bar S^g)},\qquad P_0=E_g e^{A(S_0^g)}.       \tag{2}
$$
The normalized logarithms are the finite even exterior logarithms of the body-one polynomials in (2). $P_\mu$ uses three prescribed integrals of single kernels on the same true posterior. Computing it requires only those first moments and the known Haar projector. In the full physical functional these are its coefficients at zero powers of the other independent physical tags. Those tags and their insertions can be kept inside the original numerator before coefficient extraction. Only the local mass marks in §5 are quantitatively estimated here among the nonlinear dictionary. All reference subtractions are made *after* defining the exact normalized output.

**Inputs inspected at immutable revisions.**

- November massive QCD, `yang-mills-group/OpenAI-QCD-20261104@53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7`. The proof of `shoresideK` transports a measurable held insertion through the *same* weighted chart integral, with `Cash`, width and Jacobian/cone hypotheses. `Species` and `planted` carry the inverse, both legs and Schur block for their admitted Dirac input with its chirality condition. A supported `Pack` requires exact reconstruction, actual determining support on a complex domain and both row and column costs. Equations (1) and (2) use the recipient's Majorana identity and tagged measure. [Beam/Insertion, lines 59–98](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Beam/Insertion.lean#L59-L98), [Leaf/Treasury, lines 12–57](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Leaf/Treasury.lean#L12-L57), [Runnel/Token, lines 31–35 and 69–78](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Runnel/Token.lean#L31-L78).
- October kernel `yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`. `StepData.likelihood`, `noise` and `density` retain site and bond tags and all normalization factors. `StepData.covary` proves covariance termwise under the branch hypotheses. `Forest.drape` sets trunk links to identity and leaves the free links as coordinates; `Forest.pack` integrates root-fixed invariant functions. [RG/Block, lines 36–72](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Block.lean#L36-L72), [Branch/Covariant, lines 56–67](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Branch/Covariant.lean#L56-L67), [Tree/Cut, lines 51–110](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Tree/Cut.lean#L51-L110).
- Recipient W5 `a901387556ac578738baa8c5e0c5360bcc865656`, (11)–(13), gives (1) and $f$. W2 `72cd7b4a952082f23555239bfa7ea9eef3b4bca4`, (1), (2), (12)–(14), gives spin/charge conventions, orientation and compression Pfaffian bound. [W5 physical Gaussian](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a901387556ac578738baa8c5e0c5360bcc865656/n1/research/october_route_20261125/w5_soul_step/conditional_measure/operator/open_covariance_supplier.md#L182-L234), [W2 reality and sources](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/72cd7b4a952082f23555239bfa7ea9eef3b4bca4/n1/research/october_route_20261125/w2_fermion_block/body_soul/reality_and_complete_sources.md#L148-L218).
- Recipient PR #208 `3cae3ae77c5606b1be91e309bfd443b83778d612`. In its `09/` directory, `root_fixed_source_slice.md` (1)–(2) gives the joint Haar and sector normalization; `actual_local_rms_bridge.md` §§1–2,7 gives the deterministic-test RMS and fixed-flat entropy estimate. `joint_source_projection_graph.md` §§2,5 already constructs the projected *replica* and proves a reference-only sextic. The new claims here are the quantitative comparison at the original radii, quadratic mean drift at identity and transfer of the sextic to the actual connected law. [Root-fixed projection](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/3cae3ae77c5606b1be91e309bfd443b83778d612/n1/research/cliff40_20261126/09/root_fixed_source_slice.md#L7-L48), [RMS bridge, lines 177–216](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/3cae3ae77c5606b1be91e309bfd443b83778d612/n1/research/cliff40_20261126/09/actual_local_rms_bridge.md#L177-L216), [prior replica sextic, lines 78–87](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/3cae3ae77c5606b1be91e309bfd443b83778d612/n1/research/cliff40_20261126/09/joint_source_projection_graph.md#L78-L87).
- At the stated PR #274 input, (C) is the actual $T,H,K$ deterministic-vector estimate on every eligible period and flat $V$. The nonembedded leg lower (5) uses Wilson rows and a cell inverse tail, separately from the old quartic lower. [Column estimate, lines 12–38 and §3](actual_mixed_quartic_all_period.md), [flat leg, lines 22–41](actual_mixed_source_quartic_lower_20261201.md). The local commuting mass convention is PR #93 `0990c20ef270141628cdc9ca697c9189cbf3075d`, (2)–(3), blob `e6b20fe67c6b3eb77cd533cd5a42bbae62d88544`. [Local mass sources, lines 69–94](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/0990c20ef270141628cdc9ca697c9189cbf3075d/n1/research/intrinsic_covariance_20261125/local_mass_sources.md#L69-L94).

## 1. First-moment reference on all flat fields

Set $u=\gamma^{-1}$, $\ell=2(L-1)$, $d=8+2\ell$. Every real compact history has $\|R\|\le u,\ \|Q\|\le1$. Define
$$
 b=u+2\sqrt L\,u+L(1+u),\quad
 c=\max\{d u^2,\ \sqrt L(\ell u+d u^2),\ L(2\ell u+d u^2)\}.
$$
All $S^g,\bar S^g,S_0^g$ have complex operator norm at most $b$. Let $\epsilon_X$ be the maximum adjoint link deviation from the replica on links incident to cell $X$, on this forest, and $\sigma^2=\sup_X E_{\nu_V}\epsilon_X^2$. The fixed-flat bridge gives
$$
 \begin{aligned}
 e_\beta&=(2/\beta)[6\log(10/\gamma)+K_{\rm pin}+4\log24+6\log\beta],\\
 \sigma&\le\min(2,2[A_{LJ}\sqrt{2N_P L^4e_\beta}
                   +\sqrt{16L^4e_\beta/p}]).
 \end{aligned}
$$
The constants are those of the bridge, fixed by the actual tag and patch geometry. In particular $\sigma^2=O(\log\beta/\beta)$ uniformly over periods, admitted masses and flat holonomies. The supremum in this assertion is taken **after** the expectation with $V$ held fixed.

Fix $g$. Each upper-triangular entry $s_{ij}=S^g_{ij}$ uses deterministic unit test vectors in the relevant fine or retained space. For the mixed block use its upper orientation. The pinned column estimate (C) gives $\|s_{ij}-(S_0^g)_{ij}\|_{L^2(\nu)}\le c\sigma$. Centering about its true mean only improves this bound. Independence of the slice from the orbit variables gives $E_\nu s_{ij}=(\bar S^g)_{ij}$ **at this fixed $g$**. The entry estimate uses deterministic tests for each fixed rotation.

For an ordered coordinate subset $I$ of size $2r$, the coefficient of $e^{A(S^g)}$ is $\operatorname{Pf} S^g_I$. The empty coefficient equals one and odd degrees vanish. For $r=1$ the actual moment and $P_\mu$ agree exactly. For $r\ge2$,
$$
 |[\Theta_I](P-P_\mu)|\le v_r\sigma^2,\qquad
 v_r=3{2r\choose4}\, b^{r-2}c^2.                              \tag{3}
$$
To prove it, set $D=S^g-\bar S^g$ and expand the Pfaffian along the real segment $S(t)=\bar S^g+tD$. Its first derivative at zero has mean zero since the cofactors there are deterministic for this $g$. Its second derivative at $t$ is a sum over ordered pairs of disjoint upper-triangular edges $e,f$. Each term is $\pm D_eD_f\operatorname{Pf}S(t)_{I\setminus(e\cup f)}$. This follows directly by differentiating the oriented perfect-matching expansion once per chosen edge. Deleting an edge preserves the orientation of the remaining ordered indices with the cofactor sign. There are six choices for each set of four marked vertices. Each remaining principal compression has norm at most $b$ by convexity and orthogonal compression. The complex identity $\operatorname{Pf}^2=\det$ and singular values give absolute Pfaffian at most $b^{r-2}$, including the empty minor. Hence Cauchy–Schwarz bounds the expected magnitude of each remainder term by $b^{r-2}c^2\sigma^2$ even though the minor depends on the same state. Taylor integration with weight $1-t$ supplies the factor $1/2$. Integrating over the one common $g$ proves (3). Only the choice of four marked vertices grows combinatorially with the order.

## 2. A computable reference at the identity coarse field

At $V=I$, the replica has identity fine links. Simultaneous constant SU(2) conjugation preserves each tagged scalar density, including $f$. It commutes with the fixed forest drape because trunk values are identity and the other links conjugate in the free coordinates. This is where the proof uses $V=I$. Every oriented sliced adjoint link or within-cell path product $O\in SO(3)$ therefore has a conjugation-invariant law. Its mean commutes with all rotations and equals $(E\operatorname{tr}O/3) I_3$. For a three-dimensional proper rotation,
$$
 3-\operatorname{tr}O=\|I-O\|_{\rm op}^2 .
$$
Thus each incident link has mean drift from identity at most $\sigma^2/3$. On a within-cell path the bound is $\ell^2\sigma^2/3$ by telescoping the product of orthogonal matrices. Extract the fixed AP signs before this calculation. The row normalization of $Q$ is $L^{-2}\sqrt{L^4}=1$. Convex averaging over its actual paths commutes with expectation. For $D_M=M-M_0$, $a=\ell^2/3$, $a_M=8/3+2a+\ell^2$, it follows that
$$
 \|E\Delta Q\|\le a\sigma^2,\qquad
 \|E D_M\|\le a_M\sigma^2 .                                    \tag{4}
$$
Indeed the Wilson part has eight signed, norm-one hop projectors. For the Gram part expand $Q^TQ-Q_0^TQ_0=\Delta Q^T Q_0+Q_0^T\Delta Q+\Delta Q^T\Delta Q$. The operator norm of the expectation of the last term is at most $\ell^2\sigma^2$, by its quadratic form and the deterministic-vector RMS estimate. For deterministic $z$, the same proof gives $\max(\|D_M z\|_{L^2},\|D_M^*z\|_{L^2})\le d\sigma\|z\|$. The Gram part is Hermitian, and adjointing the eight Wilson differences just reverses shifts and takes adjoint link differences with the same incident-cell and spin bounds.

To control **all three** mean kernels, define $N$ from the fine space into the direct sum of the fine and coarse spaces by $Nx=(x,Q_U x)$. Define $N_0$ using $Q_0$, and $A=N-N_0$. Then $N$ is real and $\|N\|\le\sqrt2$. For $Z=N R N^T$ and $Z_0=N_0 R_0 N_0^T$, the exact nonnormal identity is
$$
 \begin{aligned}
 Z-Z_0={}& A R_0 N_0^T+N_0 R_0 A^T-N_0 R_0 D_M R_0 N_0^T\\
 &+(A-N_0 R_0 D_M)R(A^T-D_M R_0 N_0^T).
 \end{aligned} \tag{5}
$$
Multiplication and the two resolvent identities $R-R_0=-R D_M R_0=-R_0D_M R$ verify (5). In the final line pair deterministic endpoint vectors. Place the adjoint of the left parenthesis on the left test and the right parenthesis on the right test. Each has vector RMS at most $(\ell+\sqrt2 d u)\sigma$ times its test norm. Use the pointwise bound $u$ on the intervening random $R$. Cauchy–Schwarz in the actual joint law and (4) give
$$
 \|E Z-Z_0\|\le C_Z\sigma^2,\qquad
 C_Z=2\sqrt2 a u+2a_Mu^2+u(\ell+\sqrt2 d u)^2 .                 \tag{6}
$$
Taking the top-left, top-right and bottom-right blocks yields respectively the drifts of $R,RQ^T,QRQ^T$. After multiplying by the original charges and $\sqrt L,L$, each block-entry drift in (1), including at any fixed $g$, is at most $L C_Z\sigma^2$. All constants refer to the full volume matrices. In particular (6) improves first-order RMS to second-order *mean* drift.

Apply the one-edge Pfaffian derivative along the deterministic segment from $S_0^g$ to $\bar S^g$. The same compression bound gives, for every $r\ge1$,
$$
 |[\Theta_I](P-P_0)|\le v_r^{(0)}\sigma^2,\qquad
 v_r^{(0)}=v_r+{2r\choose2} b^{r-1} L C_Z,\qquad v_1=0 .       \tag{7}
$$
Forming the original flat kernels and projecting their *whole* exponential computes the reference in (7) directly.

## 3. All degrees on a fixed window at the physical radii

For any $n$ tested coordinates, keep their original positive weights $w_i=\rho_i$ for fine sources and $w_i=h_i$ for retained coordinates. Extract coefficients by the exterior algebra homomorphism setting the untested external coordinates to zero **after the shared Haar projection**. Use the coefficient norm $\sum_I |p_I|\prod_{i\in I} w_i$, and write $e_j(w)$ for the elementary symmetric sum of order $j$, $k=\lfloor n/2\rfloor$. For either allowed reference $P_*$, put
$$
 A_w=\sum_{r=1}^k b^r e_{2r}(w),\quad
 C_w=\sum_{r=1}^k v_r^{(*)} e_{2r}(w),\qquad
 J_k(A)=\sum_{j=1}^k A^{j-1}.
$$
Use $v_r$ for the all-flat mean reference and $v_r^{(0)}$ for the deterministic identity reference. Equations (3) and (7) give
$$
 \|P-P_*\|_w\le C_w\sigma^2,\qquad
 \|\log P-\log P_*\|_w\le J_k(A_w) C_w\sigma^2 .                \tag{8}
$$
Indeed both positive-degree parts have norm at most $A_w$ by the principal-minor bound, and their $j$th powers differ by at most $j A_w^{j-1}\|P-P_*\|_w$. The logarithm terminates after $k$ powers. The empty window is exact. The finite sum $J_k$ applies for arbitrarily large original $\rho_i$. The same posterior supplies every window. The estimate holds for translated, separated and overlapping physical insertions. Its explicit cost grows with the window.

## 4. A genuine connected sextic in the generated output

At $V=I$ choose the nonembedded fine spin/site $y,\alpha$ and retained spin/site $X,j$ from the flat leg estimate (5) at the pinned input. They lie within a period-independent cell distance, and
$$
 (H_0)_{y\alpha,Xj}=z I_3,\qquad |z|\ge b_*>0
$$
with $b_*=\sqrt L/(900\sqrt{4L^4(2R_*+1)^4})$ and fixed tail radius $R_*$ of that estimate. Restrict the already defined functional to the *full three colours* of each of these two slots, ordered fine first. This restriction commutes with their colour rotations. At the replica the same-site same-spin $T_0,K_0$ colour blocks are scalar by colour symmetry and vanish by skewness. The surviving exponent is $z\sum_{ab}\eta_a O_{ab}\chi_b$ for the one shared Haar adjoint $O$. On a single triplet, exterior degrees one and two carry the vector representation and average to zero. Exterior degree three transforms by $\det O=1$. Grouping the three $\eta$'s ahead of the three $\chi$'s incurs three transpositions. Hence on this window exactly
$$
 P_0=1-z^3\eta_1\eta_2\eta_3\chi_1\chi_2\chi_3,\qquad
 [\eta_{123}\chi_{123}]\log P_0=-z^3 .
$$
For the actual polynomial, independent fine-site Haar forces the fine triplet into exterior degrees 0 or 3. The residual global colour symmetry at $V=I$ then forces the retained triplet into degrees 0 or 3 (the fine volume form is invariant). Joint even parity leaves only the body and the top term. Thus its top moment equals its top connected coefficient exactly. By (7),
$$
 |[\eta_{123}\chi_{123}]\log P+z^3|\le v_3^{(0)}\sigma^2 .
$$
Choose $\beta$ late enough for $v_3^{(0)}\sigma^2\le b_*^3/2$, independently of the period and the admitted mass. The absolute **generated** coefficient is at least $b_*^3/2$. A deterministic log reference through physical degree four necessarily leaves this coefficient untouched. Its original weighted absolute cost is at least $b_*^3\prod_{i=1}^6 w_i/2$. A uniform weighted lower needs the corresponding physical weights bounded below. The comparison also explains why exponentiating the separately projected quadratic would lose the signal.

## 5. The physical nonlinear local mass source and collisions

PR #93 defines the commuting local mass shift $\delta_y$ by adding $\delta_y\lambda_y^TC\lambda_y/2$ to the original action. Keep the zero-shift denominator. With left Grassmann derivatives and left-placed $\eta^T\lambda$,
$$
 \partial_{\eta_i}\partial_{\eta_j} e^{\eta^T\lambda}
      =\lambda_i\lambda_j e^{\eta^T\lambda},\qquad
 D_y=\sum_{i<j\text{ at }y}C_{ij}\partial_{\eta_i}\partial_{\eta_j}.
$$
The physical tilted moment, with any simultaneous canonical legs, equals $\mathcal T P$ for
$$
 \mathcal T=\prod_{y\in Y} e^{-\delta_y D_y}
 =\prod_{y\in Y}\prod_{(i,j)\in\mathcal P_y}
       (1-\delta_y C_{ij}\partial_{\eta_i}\partial_{\eta_j}) .     \tag{9}
$$
Here $\mathcal P_y$ consists of the actual six disjoint spin/colour pairs of $C=\sigma_1\otimes\varepsilon$ tensored with the three-colour identity. The six even pair operators commute and square to zero. Their product in (9) automatically includes every power from 0 to 6 with its exponential factorial, including same-site saturation. Applying the derivatives to the moment before its logarithm includes the mixed and coincident contacts. The insertion is colour invariant. The complete product can equivalently be applied across the joint Haar projection. To read a window, adjoin all twelve canonical fine slots of each marked site, apply (9), and only then restrict to the requested output slots. This also handles a marked site already occurring among the external canonical legs.

At the original positive odd weights $w_i$ and any specified finite nonnegative commuting weights $\tau_y$, the coefficient norm operator bound is
$$
 Q_{Y,w,\tau}=\prod_{y\in Y}\prod_{(i,j)\in\mathcal P_y}
 \left(1+\tau_y |C_{ij}|/(w_i w_j)\right).
$$
Deletion of an occupied pair costs at most $1/(w_i w_j)$. A repeated missing derivative contributes zero. Apply (8)'s moment bound on the enlarged window to obtain
$$
 \|\mathcal TP-\mathcal TP_*\|_{w,\tau}
       \le Q_{Y,w,\tau} C_w\sigma^2 .                              \tag{10}
$$
This covers the full mass-source **moment polynomial**, at any multiplicity and all original radii on that finite window. For its connected coefficients through total commuting degree $s$, work in the quotient by total mass degree $>s$. The augmentation ideal of joint even terms in the algebra of $n$ odd slots and truncated commuting marks has power $\lfloor n/2\rfloor+s+1$ zero. Both augmented norms are bounded by $A'=1+Q_{Y,w,\tau}(1+A_w)$. The power-difference proof of (8) gives $J_{k+s}(A')Q_{Y,w,\tau} C_w\sigma^2$ for the connected error through that degree. This gives any fixed Taylor coefficient with its original contact. An analytic logarithm on an entire complex mass polydisc would additionally need a zero-free scalar mass moment there.

## Reproduction and review

From the repository root, use the native Lean compiler from the repository's `lean/lean-toolchain` release and Python 3. The commands in this workspace were

```sh
cd n1/research/cliff40_20261126/04/renko_november_generated_admission
/tmp/lean-4.19.0-linux/bin/lean -DwarningAsError=true -o /tmp/renko-final-centered.olean CenteredPhysicalSourceReference.lean
python3 -I -B verify_centered_physical_source_reference.py
sha256sum CenteredPhysicalSourceReference.lean verify_centered_physical_source_reference.py
```

On another machine the first executable may be replaced by the installed Lean 4.19.0 `lean`. The file imports only `Std`. The native compiler used here reported commit `6caaee842e94`. Both the compilation and the exact verifier exited 0.

- Lean proves the arbitrary-order signed matching expansion with two distinct centered factors under one normalized linear expectation. It also proves the bijection between ordered disjoint edge pairs and a four-subset with one of six orderings, and the signs after successive Pfaffian index deletions. Eight printed axiom receipts use at most `propext` and `Quot.sound`. No custom axioms or placeholders are declared. The physical law, matrix norm estimates, Haar representation argument and spatial quantifiers in §§1–5 are the written proof.
- The Python verifier uses exact rationals and oriented Grassmann products. It compares the three-kernel source exponential with direct Berezin coefficients at a common signed denominator of −58, reconstructs the full joint connected-log first variation as zero, and obtains $24/841$ for a coincident second-order fixture. It checks six common-rotation sextics, 21 Pfaffian Hessians of sizes 4, 6, 8, 17 rotation orbits with the exact one-third mean bias, and 64 rectangular nonnormal instances of (5), including 48 nonzero remainders. Three separate twelve-slot fixtures check every one of the 4096 fine-source masks and each mass power 0–6 against the original signed mass insertion of (9). The finite rotation projector used in the small spin fixture agrees with Haar on the tested representation by its first and second moments. The finite input matrices and scalar weights implement algebraic checks. The physical bounds use the actual pinned posterior in the proof.
- SHA-256 for the Lean file is `d58537863c3f0e6303514e8cb41c3b0e3b94a39d2a2533c0057acc5d0d344069`. SHA-256 for the Python file is `39b79e933116016f032858e55999b4363349838ab648e78f9f3efe2cf96ebc5d`.

A separate OpenAI Codex reviewer assigned to scope and mathematics checked the pinned PR #208 slice, fixed-flat RMS and replica sextic, the PR #274 nonembedded leg, and the PR #93 mass convention. The reviewer independently checked the Pfaffian derivative count, the orientations of the two nonnormal resolvents, the sextic selection rule and the distinction between mass moments and connected jets. The review found the proof valid on the stated domain and requested the explicit fixed-weight and mass-jet qualifiers in the result. The reviewer independently replayed the eight Lean declarations and the final Python verifier at the hashes above. In the twelve-slot fixtures the reviewer checked the direct oriented vacuum coefficient and the mass-independent completely saturated numerator against the six-pair derivative formula. This is internal AI review.
