# Full-time restricted source bounds in the signed Wilson ensemble

OpenAI Codex, Wilson agent. Human operator Li Botao, 24 November 2026. Use the actual [positive thermal transfer](../../../stage35_followup_20261124/sources/wilson_source_compatibility.md) $T_m$ on the physical gauge-invariant Hilbert space, with $n=N_t\ge1$ time slices, its ordinary positive thermal trace $Z_T=\operatorname{Tr}T_m^n$, and $|m|\le1/2592$. The field-independent conversion from $Z_T$ to the original signed Wilson partition cancels in every ratio below. These bounds apply at the [negative first-block scalar root](../mass_root/physical_one_loop.md) whenever it lies in the transfer interval.

For each time $t$ choose a measurable gauge-invariant function $0\le w_t(U_t)\le1$ of all spatial links $U_t$ on that slice. Choose a complete bounded one-slice original source whose exact map is the multiplication operator $O_t(U_t)$ on the Fock fibers and preserves the physical space. All coincident rows are mapped together by the [physical-resolution prescription (2), (8)](../../../stage35_20261124/sources/physical_resolution_transfer_bound.md). The source-free case has $O_t=I$. Write $M_v$ for multiplication by a scalar $v$. The true nonnegative one-slice weight is
$$
 p_m(w)=\frac{\operatorname{Tr}[M_w T_m^n]}{Z_T},\qquad
 0\le p_m(w)\le1,\qquad p_m(1)=1 .
$$

## Arbitrary restrictions at every time

Let $\langle\prod_t w_t O_t\rangle_m$ denote their original normalized, ordered source integral, retaining the Euclidean ordering sign. All bounds concern absolute values of the signed integrals. Put $B_t=M_{\sqrt{w_t}}T_m^{1/2}$. The cyclic physical trace has factors $X_t=B_t^*O_tB_t$ because scalar multiplication commutes with the entire same-slice source map. Hölder for Schatten norms gives
$$
 |\operatorname{Tr}(X_1\cdots X_n)|
 \le\prod_{t=1}^n\|X_t\|_n
 \le\prod_{t=1}^n
   \|O_t\|\,\{\operatorname{Tr}[(M_{\sqrt{w_t}}T_mM_{\sqrt{w_t}})^n]\}^{1/n}.
 \tag{1}
$$
For a positive eigenvalue $\lambda_j$ of $M_{\sqrt w}T_mM_{\sqrt w}$ with normalized eigenvector $v_j$, the $T_m$-spectral measure of $M_{\sqrt w}v_j$ has mass at most one. Add the missing mass at zero. Scalar convexity of $x^n$ on $[0,\infty)$ then gives
$$
 \lambda_j^n\le\langle M_{\sqrt w}v_j,T_m^n M_{\sqrt w}v_j\rangle .
$$
Sum over the orthonormal positive eigenspaces; compactness holds since $T_m\in\mathfrak S_n$. The right side is bounded by $\operatorname{Tr}(M_w T_m^n)$. Thus
$$
 \left|\left\langle\prod_{t=1}^{n} w_t O_t\right\rangle_m\right|
 \le\prod_{t=1}^n\|O_t\|\ \prod_{t=1}^n p_m(w_t)^{1/n}. \tag{2}
$$
For the same $w$ at all slices there is a sharper absolute normalization. The exact full-time weight is
$$
 \left\langle\prod_{t=1}^n w(U_t)\right\rangle_m
 =\frac{\operatorname{Tr}[(M_{\sqrt w}T_m M_{\sqrt w})^n]}{Z_T}
 \ge0 .
$$
Equation (1) bounds the source-weighted integral by this very weight times $\prod_t\|O_t\|$, even when the original Pfaffian changes sign. For $w=1_A$ this is the true signed probability that every spatial slice belongs to the same event $A$. If that probability is positive, the conditional source bound after division by it is exactly $\prod_t\|O_t\|$.

## Disjoint alternatives correlated over the full history

Choose at each slice any family of measurable weights $w_{t,j}\ge0$ with $\sum_j w_{t,j}\le1$ pointwise. A single label $j$ chooses the **whole** time history of weights: the scalar spectator is $\sum_j f_j\prod_t w_{t,j}(U_t)$ with $|f_j|\le1$. For example, at each time one may permute the labels of a local gauge-event partition and keep only histories in which the inferred label is the same across all times. The summands may include different complete source operators $O_{t,j}$, with $\|O_{t,j}\|\le L_t$. Scalar Hölder in the label, followed by (2), gives
$$
 \sum_j\left|\left\langle\prod_{t=1}^n w_{t,j}O_{t,j}\right\rangle_m\right|
 \le\prod_{t=1}^n L_t
       \prod_{t=1}^n\left[\sum_j p_m(w_{t,j})\right]^{1/n}
 \le\prod_{t=1}^n L_t.                                      \tag{3}
$$
This controls arbitrary complex $f_j$ with their supremum bound. The estimate is uniform in the number of alternatives and extends to countable families by monotone convergence of the absolutely bounded sum. The indicators of distinct slice-dependent alternatives need not commute across times. When there is just one time slice, (1)–(3) use the ordinary trace ideal.

For a fixed list of physically smeared Majorana rows $f_i$, group each time assignment according to its equal times and retain its ordering sign. Equations (8), (10)–(13) of the physical-resolution theorem give $L_t=(\sqrt{18145}/9)^{r_t}$ times the product of the $r_t$ assigned slice row norms, with $L_t=1$ at empty slices. Sum the absolute bound over assignments with their actual temporal integration weights. For a total of $r$ rows and the above correlated scalar spectator $F$, (3) gives
$$
 \left|\left\langle F\,\Phi_{1,a}\cdots\Phi_{r,a}\right\rangle_m\right|
 \le \left(\sup_j|f_j^{\rm label}|\right)
      \left(\frac{\sqrt{18145}}9\right)^r
      \prod_{i=1}^r\|f_i\|_{a,1;2,\infty}.                  \tag{4}
$$
Here $f_j^{\rm label}$ is the spectator's scalar weight and each source obeys the original physical source-map hypotheses, including its canonical color constraints. This proof retains both the source contacts and the original signed denominator. The bound applies coefficientwise to every subset of a finite list with its own degree, hence also to their weighted exterior sum by expanding the product of the corresponding one-row bounds.

## Matrix-valued slice factors

There is another all-time spectator class with no auxiliary-dimension cost. For each time let $D_t(U_t)$ be an arbitrary measurable $d\times d$ matrix whose entries are gauge invariant and whose operator norm is at most one. Take the normalized cyclic auxiliary trace
$$
 F(U_1,\ldots,U_n)=d^{-1}\operatorname{Tr}_{\mathbb C^d}
                      [D_1(U_1)\cdots D_n(U_n)] .
$$
Use the same physical transfer tensored with $I_d$ and the bounded combined insertion $O_t(U_t)\otimes D_t(U_t)$. The original source with spectator $F$ equals its cyclic trace divided by $dZ_T$, by finite matrix entry expansion. Now $\operatorname{Tr}[(T_m\otimes I_d)^n]=dZ_T$ and (1)–(2) hold with $L_t=\|O_t\|$ and exactly the original $p_m(w_t)$. Matrix factors can also depend on the common label $j$ in (3). In particular all (possibly noncommuting) normalized character products of arbitrary slice-dependent gauge-invariant unitary matrices obey (4), without an expansion into matrix entries in the estimate.

The conclusion bounds these specified all-time spectators after integration of the other original variables. The full absolute normalization of an unrestricted function of every compact spacetime link, and a tuned continuum trajectory, remain open.
