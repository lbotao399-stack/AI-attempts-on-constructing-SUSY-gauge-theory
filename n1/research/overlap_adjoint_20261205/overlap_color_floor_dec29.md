# Uniform cost of transporting an adjoint color or a color line

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, D01.2 and Xu U08–U09.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 29 December 2026 UTC.
Input [e2fc2681774adf8dee2a0175cefb03b0f4b91b61](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e2fc2681774adf8dee2a0175cefb03b0f4b91b61).

Use the original massless adjoint Majorana half-overlap, gauge measure,
boundary conditions, fitted selection, hypotheses and order of limits
of [Tails §§1–5](overlap_cell_tails_dec29.md). Retain the original
bare coupling $g^2=4/\beta_{\rm bare}$. All distances here are
in fine bonds. All powers of a norm on a list use counting measure.

* [Clover (1) and its conventions](ward20_current_and_defect.md)
  **b329e53892664337843c780a5750c964309e57af**.
* [Collar §1](gauge_weight.md)
  **b48862a87ad76d1e70707bb647f582671a73238f**.
* [Common (1)–(3)](overlap_schedule_common_dec26.md)
  **c07cdcd69795530093b3566ba10ce8640ca61923**.
* [Bare (8)–(9)](overlap_occupied_trajectory_dec24.md)
  **861e6c03a5bd8857304e336f339076d1115f7b58**.
* [Moments §2, (2)](overlap_spectrum_moments_dec25.md)
  **3ba214df5fb8784b392252b6ff4ea6bbcd7d7dc8**.
* [Directors §§1–3](../mass_gap_D01_actual_flagged_shell_cofactor_and_adaptive_core_20261230/D01-original-global-weak-residual-null-color-intensity-dichotomy-dec29.md)
  **0c97a89c993280cb1ee9fc06a437f174533c397b**.

## 1. Consequence on the same original histories

Let $O_e=\operatorname{Ad}U_e$ carry the color at the head of
an oriented link $e$ to its tail. Use either the color vector
representation or the action $S\mapsto O_e S O_e^T$ on real
symmetric traceless color matrices with Hilbert–Schmidt metric.
Denote the action of a link on the chosen space by $\pi(U_e)$.
Allow any fixed number of copies, complexification and the original
spin seam signs on vector copies. For $e=(x,z)$ write
$(\nabla^U v)_e=v(x)-\pi(U_e)v(z)$, including the seam sign if
present. Count each unoriented link once.

There is one event $\mathcal B$ satisfying Tails (7)–(8) such that
on every remaining configuration at all sufficiently large cutoffs
$$
       \boxed{\quad \|\nabla^U v\|_p\ge c_p g\|v\|_p
                \quad(p=2,4),\qquad\text{for every }v.\quad}        \tag{1}
$$
In particular the covariant nearest-neighbor Laplacian in either
representation has a quadratic form lower bound $c_2^2 g^2$.
Both the domain of (1) and the event are independent of the
chosen low mode, its multiplicity and its concentration. The
exceptional **source contribution** in (8) of Tails includes the
complete opposite-chirality comparison with independent sharp
partitions and the original signed division.

## 2. Finding enough well-conditioned clovers

Use the six columns $Y=(F_{\rho\sigma}/g)_{\rho<\sigma}$ of
Moments, in the Euclidean metrics there. The ordered singular values
are $s_1\ge s_2\ge s_3$. Here $\kappa>0$ denotes the clover
variance of Moments. With $P=(YY^T)^{-1/2}Y$ set to zero at rank
loss, the two traces in that estimate give
$$
 \mathbb E_0 |Y|^2 \longrightarrow 18\kappa,\qquad
 \mathbb E_0\operatorname{tr}(YP^T)
          \longrightarrow \mathbb E_{\rm G}\operatorname{tr}\sqrt{YY^T}.
$$
The norm is Hilbert–Schmidt. These are the bare vacuum means.
The underlying law is exactly the same by Common (1), irrespective
of auxiliary resolution. The left trace is at most $s_1+s_2+s_3$
also at rank loss.

For the Gaussian expectation, orthogonalize its three independent
rows in order in six dimensions. The sum of the three residual
lengths is the pairing of $Y$ with the resulting orthonormal rows
and is bounded by the trace norm. Conditionally on earlier rows,
the new length divided by $\sqrt\kappa$ is a Euclidean Gaussian
length in dimension $l=6,5,4$ respectively. Its mean from the
radial integral is $\sqrt2\,\Gamma((l+1)/2)/\Gamma(l/2)$.
Consequently
$$
 \frac{\mathbb E_{\rm G}\operatorname{tr}\sqrt{YY^T}}{\sqrt\kappa}
 \ge\frac{27}{16}\sqrt{2\pi}+\frac83\sqrt{\frac2\pi}
 >\frac{371}{144}\sqrt6>\frac{25}4 .
$$
Indeed the middle expression as a function of $\pi$ increases
above $3$, and $6\cdot371^2>900^2$. By the two trace bounds,
$\mathbb E_0(s_1+s_2)\le\sqrt{2\mathbb E_0 |Y|^2}$ and
$\mathbb E_0 s_3^2\le\mathbb E_0 |Y|^2/3$. Thus eventually
$$
  \mathbb E_0 s_3\ge\sqrt\kappa/4,\quad
  \mathbb E_0 s_3^2\le7\kappa,\quad
  \mathbb E_0\mathbf1_{\{s_3\ge\sqrt\kappa/8\}}\ge1/448 .          \tag{2}
$$
For the last step bound the part on the complement by
$\sqrt\kappa/8$ and apply Cauchy–Schwarz on the indicated set.
This derives the needed lower bound from two supplied mean
measurements without any inverse moment at rank loss.

Take $u=\lceil y^{9/20}\rceil$ and partition the periodic box
into rectangles of integer sides in $[u,2u]$, absorbing each
last remainder in its preceding interval. On every cell use its
normalized counting mean of the indicator in (2). The weights
meet Tails §1. Declare $\mathcal B$ if any cell has a fraction
less than $1/896$ of sites satisfying (2)'s singular-value test.
By (2) each failure requires a deviation of at least $1/896$ in
that bounded singlet. Tails (7)–(8) apply to all cells together.
Write $G$ for the set of sites passing the test.

## 3. From a clover to link differences

In the given orthonormal color coordinates take
$T_i=-\mathrm i\sigma_i/2$ for $i=1,2,3$, where $\sigma_i$
are the Pauli matrices. Write $d\pi$ for the differentiated
representation. Then
$$
 \sum_{\substack{1\le i\le3\\\mathrm{color\ metric}}}
                 |d\pi(T_i)v|^2
     =\begin{cases}2|v|^2&\text{on colors},\\
                     6|v|^2&\text{on traceless symmetric matrices}.
       \end{cases}                                                 \tag{3}
$$
The vector formula uses the three cross products. For the other
formula diagonalize the real symmetric matrix by an oriented
orthonormal basis change. If its eigenvalues are $r_1,r_2,r_3$,
the sum of the squared commutators is
$2\sum_{\substack{i<j\\\mathrm{color\ pairs}}}(r_i-r_j)^2
=6|v|^2-2(\operatorname{tr}v)^2$.
Add real and imaginary parts for complexified copies. At a site
of $G$, $YY^T\ge(\kappa/64)1$. Apply this inequality to the
linear map $T\mapsto d\pi(T)v$ and use (3). It gives
$$
   \sum_{\substack{1\le\rho<\sigma\le4\\\mathrm{planes}}}
           |d\pi(F_{\rho\sigma})v|^p
       \ge 6^{1-p/2}(\kappa/32)^{p/2}g^p |v|^p .                   \tag{4}
$$

For a clover leaf $U$ conjugate to $\exp(2\theta T_3)$,
Collar gives $\cos\theta>1-1/(2\cdot120^2)$.
Here $U-U^{-1}$ is conjugate to $4\sin\theta\,T_3$.
The vector frequencies of $d\pi(T_3)$ are $0,\pm1$ in units
of $\mathrm i$, and the symmetric square takes sums of two
such frequencies. At absolute frequency one the ratio of
$4|\sin\theta|$ to $2|\sin\theta|$ is two away from zero.
At absolute frequency two the ratio of $8|\sin\theta|$ to
$2|\sin(2\theta)|$ is $2/\cos\theta<3$. At zero either way
the differentiated vector vanishes. Therefore
$$
 |d\pi(U-U^{-1})v|\le 3|(1-\pi(U))v|.
$$
Telescope the four link differences around the leaf, retaining
the seam signs. Their product around a plaquette is positive.
The clover factor $1/8$ and the four leaves give
$$
 |d\pi(F_{\rho\sigma}(x))v(x)|^p\le
 (3/8)^p 16^{p-1}
 \sum_{\substack{U\in\mathrm{clover}_{\rho\sigma}(x)\\
                  e\in\partial U\ \mathrm{link\ occurrences}}}
                          |(\nabla^U v)_e|^p .
$$
Each unoriented link meets six elementary faces and each face
has four base points. Summing (4) yields
$$
   g^p \sum_{\substack{x\in G\\\mathrm{sites}}}|v(x)|^p
       \le
       \frac{24(3/8)^p16^{p-1}}{6^{1-p/2}(\kappa/32)^{p/2}}
                                 \|\nabla^U v\|_p^p .              \tag{5}
$$

## 4. Filling every cell

In a cell $B$, join $x\in B$ to $z\in B\cap G$ by changing
coordinates in the order $1,2,3,4$. The length is at most $8u$.
For a fixed unoriented edge in direction $\mu$ at most $2u|B|$
ordered pairs use it. Indeed the earlier coordinates of $z$ and
later coordinates of $x$ are fixed and the two coordinates in
direction $\mu$ are free. This gives at most $|B|$ times the
side in that direction. By isometric transport along this path,
$$
 |v(x)|^p\le2^{p-1}
 \left(|v(z)|^p+(8u)^{p-1}
   \sum_{\substack{e\in x\to z\\\mathrm{path}}}|(\nabla^U v)_e|^p\right).
$$
Average in $z$ and sum in $x$, using $|B\cap G|\ge |B|/896$.
Summing over cells gives
$$
 \|v\|_p^p\le896\cdot2^{p-1}
 \left(\sum_{\substack{x\in G\\\mathrm{sites}}}|v(x)|^p
                  +2u(8u)^{p-1}\|\nabla^U v\|_p^p\right).
$$
By Common and Bare, $\beta_{\rm bare}/y$ stays between two
positive constants. Thus $gu\le C y^{-1/20}$ eventually.
Multiplication by $g^p$ and (5) prove (1).
The argument also works on a single cell if one keeps its
internal links and all links of the incident clovers. No bound
on the number of adjacent failing sites inside a cell was used.

## 5. The aligned alternative in the actual tangent calculation

Use the two quaternion color columns $p,w$, their real color
Gram matrices $P,W$ and $\alpha=\|p\|_4^2>0$, $\beta=\|w\|_4^2>0$
of Directors. In this section $\beta$ is a norm, distinct from
$\beta_{\rm bare}$. Denote the traceless parts by
$P^\circ=P-\tfrac13|p|^2 1$ and $W^\circ=W-\tfrac13|w|^2 1$.
For Directors' overlap $O$ and four-direction tangent $M_i(x)$
of color $i$, Directors (1) gives exactly
$$
 \begin{aligned}
 \tfrac23 O
 &=\frac{1}{4\alpha\beta}
      \sum_{\substack{x\ \mathrm{sites}\\i\ \mathrm{colors}}}
                       \|M_i(x)\|_{\rm HS}^2
    +\frac{1}{\alpha\beta}
      \sum_{\substack{x\\\mathrm{sites}}}
                        \operatorname{tr}(P^\circ(x)W^\circ(x))\\
 &\le\frac{1}{4\alpha\beta}
      \sum_{\substack{x\ \mathrm{sites}\\i\ \mathrm{colors}}}
                       \|M_i(x)\|_{\rm HS}^2
    +\frac{\|\nabla^U P^\circ\|_2\|\nabla^U W^\circ\|_2}
               {c_2^2 g^2\alpha\beta}.                              \tag{6}
 \end{aligned}
$$
The last inequality is (1) applied after subtracting the trace.
It holds for **every** pair on the same complement of $\mathcal B$.
There is no selection of a sign or eigenbasis of the director.
If $O\ge b>0$ and the first term is at most $b/3$, each
traceless Gram has norm at least $b/3$ times the corresponding
$\alpha$ or $\beta$, because $\|P^\circ\|_2\le\alpha$ and
$\|W^\circ\|_2\le\beta$. In particular
$$
   \|\nabla^U P^\circ\|_2\ge (b/3)c_2g\alpha,\qquad
   \|\nabla^U W^\circ\|_2\ge (b/3)c_2g\beta .
$$
This excludes the indicated aligned regime with either relative
traceless Gram gradient below that scale, up to the absolute source
cost (8) of Tails. Directors §3 gives only a relative error tending
to zero, which may exceed this scale. Equation (1) is a bound for
the connection difference. The spin-curvature terms of the Dirac
operator remain. The disjoint case, aligned modes at or above the
displayed gradients, and the sharp physical comparison on the whole
complement of $\mathcal B$ remain open.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
