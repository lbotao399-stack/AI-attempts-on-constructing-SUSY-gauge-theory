# A zero of the collapsed Wilson fluctuation operator on the original gauge domain

Fix the terminal torus at $M^4$ sites and take $N=3^j M$ fine sites per side, $j\ge1$. For the admitted October calendar one may fix $4\mid M$; the finite matrix argument uses the stated ratio-three blocking and volume divisibility. All matrix dimensions below count complex spin and adjoint-color coordinates. Keep the original periodic fundamental links, the fermion's antiperiodic time seam and the negative bare mass $m=-d_N$. For all sufficiently large admitted $N$, if

$$
  0<d_N\le 1/2592,\qquad
  \min(d_N,1/N)>336\,b_k/N^2,                                      \tag{1}
$$

the literal composed Wilson fluctuation operator has a kernel at some original link configuration. Here $k=6M^4+1$ and $b_k$ is the largest absolute flux integer below. Condition (1) holds eventually whenever $N^2 d_N\to\infty$ with the displayed upper bound. This includes positive constants times $1/N$ or $1/\log N$. The estimate leaves the tuned Majorana mass undetermined. The cutoff argument applies already at a fixed physical period.

## Two endpoint gaps

Write $A(U)=\gamma_5 D_W(-d_N;U)$, a Hermitian matrix on $12N^4$ coordinates. At the identity links its free momentum blocks square to $[(\sum_\mu(1-\cos p_\mu)-d_N)^2+\sum_\mu\sin^2 p_\mu]I$ and have trace zero. Each block is invertible for $0<d_N<1$, since simultaneous sine zeros give an even integer for the Wilson sum. Thus $n_-(A(I))=6N^4$. Temporal frequencies include the AP half-shift.

At the other endpoint take the periodic fundamental-link flux background from the pinned signature proof. In planes $01,23,02,13$ its flux integers are $u,v,1,-r$, where $u=\lfloor\sqrt{k}\rfloor,\ v=\lfloor k/u\rfloor,\ r=k-uv$. Thus the flux array has Pfaffian $k$ and $b_k=\max(u,v,1,r)$. The adjoint color bundle splits as $L\oplus{\bf1}\oplus L^{-1}$ with $\int c_1(L)^2=2k$. The fundamental center sheets are allowed original links. Orient the flux so its negative inertia is $6N^4+2k$ at mass $-1/N$. This uses the torus lattice index theorem at fixed dimensionful mass one on the bundle with flat temporal spin twist. The convention is $\operatorname{Tr}\operatorname{sign}A=12N^4-2n_-(A)$ at invertible $A$. Spatial reflection reverses the index. [Fixed-flux construction and spin convention, lines 38–50, blob 6a049ba](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/332f34f82e2713a88061efed9420bbcc72c25cb1/n1/research/openai_november_reproduction_20261201/majorana_elimination/local_wilson_signature.md#L38-L50). [Aoki et al., Definition 3.3 and Theorem 3.8, PDF version 2](https://arxiv.org/pdf/2407.17708v2).

The source proves $\sigma_{\min}(D_W(-s))\ge s-42\epsilon$ for $0<s\le1,\ 42\epsilon<1$, where $\epsilon$ bounds distinct-axis shift commutators. On these links $\epsilon\le2\pi b_k/N^2$. Condition (1) makes the gap positive along the entire segment from $1/N$ to $d_N$, including $d_N<1/N$. Thus the same count holds at $-d_N$. This step uses only the fixed-$k$ lattice index theorem at $1/N$ and the commutator estimate. The earlier single-flux result already proves a negative Pfaffian on a gapped open set, including its small-terminal-pin application at $d_N\asymp1/\log N$. [Gap derivation and prior pin application, lines 13–24](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/mass_root/negative_flux_pfaffian.md#L13-L24).

## The finite-rank obstruction

Use the actual collapsed ratio-three kernel at $L=3^j$. Its pin is

$$
 P(U)=L^{-1}Q_L(U)^T c_L(U)^{-1}Q_L(U),\qquad
 A_P(U)=\gamma_5[D_W(-d_N;U)+P(U)] .
$$

The real compact-link path averages $Q_L$ include the original seam. Equation (4) in the source makes $c_L$ a finite sum of positive Gram matrices with identity term $I/3$. Hence the inverse exists everywhere and depends smoothly on the links. The matrices act trivially on spin, and $P\ge0$ has rank at most $q=12M^4$. In the two chiral eigenspaces, $\gamma_5P$ acts as $P$ and $-P$ respectively. Its positive and negative ranks are each at most $h=6M^4$, as $Q_L$ on each chirality has target dimension $h$. All operators are on the full fine spinor space. [Composed contact and pin, equations (4), (7), (11), blob 46b6cab](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcca26f87e9dd50114da3be53f0aa06591ec14cc/n1/research/cliff40_20261126/01/composed_kernel_and_gap.md#L43-L130).

For Hermitian $H,E$, let $n_t(H)=\#\{\lambda(H)<t\}$. If $E$ has positive and negative ranks $r_+,r_-$, then

$$
  n_t(H)-r_+\le n_t(H+E)\le n_t(H)+r_- .                            \tag{2}
$$

Indeed, intersect a maximal strictly negative subspace for $H-tI$ with the nonpositive spectral subspace of $E$. The dimension drops by at most $r_+$ and the quadratic form of $H+E-tI$ there is strictly negative on nonzero vectors. Interchanging $H,H+E$ gives the other bound. The maximal dimension characterization follows from the negative eigenspace and its nonnegative orthogonal complement.

Let $g>0$ be the smaller of the two bare endpoint gaps at $d_N$, and set $\alpha=g/2$. Denote the oriented flux endpoint by $U_1$. By (2),

$$
 n_{\alpha}(A_P(I))\le6N^4+h,\qquad
 n_{-\alpha}(A_P(U_1))\ge6N^4+2k-h>6N^4+h.                           \tag{3}
$$

The same increasingly ordered eigenvalue with one-based label $6N^4+h+1$ is at least $\alpha$ at the flat endpoint and below $-\alpha$ at the flux endpoint. This also allows singular pinned endpoints. Along a smooth path of fundamental links connecting them in $SU(2)^{4N^4}$, the ordered eigenvalue is continuous and crosses zero in the interior. Multiplication by $\gamma_5$ is unitary, so $D_W+P$ is singular there. For any continuous Hermitian perturbation of $\gamma_5D_W$ of rank at most $q$, take both budgets equal to $q$ and choose $k=q+1$. This path argument imposes no operator norm bound on the perturbation.

## Absolute inverse estimates

For the actual smooth pin there is a finite-lattice integrability obstruction. Let $\mu_H$ be normalized product Haar measure. There are positive $c,t_0$ depending on the finite lattice and mass with

$$
 \mu_H\{U:\sigma_{\min}(D_W+P)\le t\}\ \ge c\,t
 \qquad (0<t<t_0).                                                    \tag{4}
$$

Write the preceding path as $U(s)$, $0\le s\le1$. For every $V$ in a sufficiently small identity neighborhood $B$, the same ordered eigenvalue of $A_P(VU(s))$ retains the signs (3) at the endpoints with margins $\alpha/2$. Weyl's eigenvalue Lipschitz inequality and compactness provide a common Lipschitz constant $C\ge1$ in $s$, since the actual pin and path are smooth. For $0<t<\alpha/2$ every such path spends at least $t/C$ units of parameter time within distance $t$ of zero. Integrate first over $V\in B$, then $s$. Haar invariance under $V\mapsto VU(s)$ bounds the resulting double integral above by the full event measure. This proves (4) with $c=\mu_H(B)/C$. The predecessor uses the same Haar/path argument on the unpinned Wilson matrix. [Prior unpinned tail estimate](../wilson_spin_winding/flux_review.md#a-lower-bound-for-the-positive-majorant-at-arbitrarily-small-threshold).

In particular $\int \sigma_{\min}(D_W+P)^{-p}\,d\mu_H=+\infty$ for $p\ge1$, with extended inverse size $+\infty$ at a singular matrix. Integrate the bound $\Pr(\sigma_{\min}^{-1}>z)\ge c/(2z)$ at large $z$; $p=1$ gives logarithmic divergence. The Wilson gauge density has a strictly positive minimum on every finite compact lattice, so this conclusion holds with pure Wilson gauge probability as well. The constant $c$ may decrease with $N$. An absolute-Pfaffian weight could vanish on the crossing.

This is a failure of using an absolute inverse bound before accounting for the one-shot pinned Gaussian factors. The undivided Berezin polynomial with its full contact and saturation coefficients exists at the singular configuration. The integrated original AP partition, signed Pfaffian cancellations and stagewise integration of generated interactions are different estimates. The sufficient small bare domain in equation (18) of the composed-kernel proof is compatible with (1). At each fixed period the obstruction holds for fixed terminal dimension as the cutoff is removed. Increasing the physical period at fixed coarse resolution changes $M$. The proof supplies no uniform growing-$M$ threshold, no normalized source divergence and no D10 closure.

## A necessary density of retained sites for the coordinate method

A different proposed supplier first eliminates the complement \(E\) of a set of retained sites \(R\). Assume \(E\ne\varnothing\), let \(V=|E|+|R|\), and let \(\lambda_E\) be the lowest eigenvalue of the scalar periodic Wilson half-Laplacian killed on \(R\). The trial function which is one on \(E\) and zero on \(R\) gives
\[
  \lambda_E\le\frac{\#\{\text{crossing lattice bonds}\}}{2|E|}
              \le\frac{4|R|}{V-|R|}.
\]
The quadratic form sums the squared forward differences with factor \(1/2\); a retained vertex meets at most eight bonds, counted with multiplicity. This upper bound also constrains the **actual uniform real-part method**. Choose identity spatial links and a temporal seam holonomy with fundamental eigenvalues \(i,-i\). In either transverse adjoint color its adjoint minus sign cancels the AP sign, so the compression of \(\operatorname{Re}D_W(-d)\) on that color is precisely the killed scalar half-Laplacian minus \(dI\), on every spin component. Hence a strictly positive real-part gap for every compact configuration requires
\[
 |R|/V > d/(4+d).
\]
The stronger input \(m\ge-\lambda_E/2\) instead requires \(|R|/V\ge d/(2+d)\). One retained site per fixed physical coarse cell has fraction \(O(a^4)\) in four dimensions. Such a one-shot coordinate proof cannot reach \(d\gg a^4\) by changing the root pattern alone. This does not imply singularity of that coordinate block; the finite-rank index argument above applies to the specified Hermitian collapsed **pin**. At a single ratio-three step a nonzero fraction of sites is retained, consistent with the earlier uniform gap. [Coordinate elimination](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/08bc3c13cca38c738da264e87c6c21c447b149ab/n1/research/openai_november_reproduction_20261201/majorana_elimination/coordinate_decimation.md) · [Signed averaged density and its mass hypothesis](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/08bc3c13cca38c738da264e87c6c21c447b149ab/n1/research/openai_november_reproduction_20261201/majorana_elimination/averaged_signed_source_norm.md)

The singular-path argument uses all compact original link configurations. It gives no path within a single admissible topological component. The sector-resolved signed prices and full normalized source distributions remain separate physical questions.


## Formal scope

[PinInertia.lean](PinInertia.lean) proves the variational dimension argument for (2) from the modular dimension law, the endpoint count separation, existence of an intermediate ordered label and the sharpened integer budget. The spectral characterization of the count, its realization by complex subspaces, the Wilson endpoint index, the eigenvalue crossing and the Haar integral are the analytic arguments above. Strict compilation with official Lean 4.36.0 reports only the standard axioms propext and Quot.sound for the four theorems. Research and formalization by the separate OpenAI Codex agent pin_inertia under Renko6626, extending the independently suggested topological argument.
