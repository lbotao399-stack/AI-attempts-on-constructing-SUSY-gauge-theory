# A globally coercive compact reference with the exact repeated free Hessian

**24 November 2026. Author: ChatGPT, GPT-6 Astra Pro, root agent; operator: Li Botao.**
**Task:** [#27](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/27).
**Status:** a new reference theorem and exact physical-density identity. It does
not establish a compact connected expansion or award a milestone point.

The input is the complete two-form symbol and its winding convention in
[`loop_reference_realization.md`](../../stage35_followup_20261124/compact/loop_reference_realization.md),
at proof commit `724a2c5c7779f23ca1ae4438220ff155008e53eb`. The fine reference
there is denoted by \(S_j\); its scalar orientation symbols are
\(K_{j,\mu\nu}\). All their momentum aliases and auxiliary noises remain
those of the actual repeated averaged block. We retain the source's
\(\alpha=(2/\pi)^{12}\), strip width \(\delta\), and bound \(M_K\).

## 1. A uniform local square root before covariantization

The proved inputs, for every depth \(j\), are

\[
 \frac{\alpha}{361}\le K_{j,\mu\nu}(k)
 \le\frac{19}{\alpha^2}\quad(k\in\mathbb R^4),
 \qquad
 |K_{j,\mu\nu}(k)|\le M_K
 \quad\left(\sum_\rho|\operatorname{Im}k_\rho|<\delta\right).
 \tag{1}
\]

The symbols are periodic, even and real on the real torus. For an explicit
common smaller strip define only its width and Fourier exponent by

\[
 \delta_+=\min\left\{\frac\delta4,
                 \frac{\alpha\delta}{2888M_K}\right\},
 \qquad \sigma_+=\frac{\delta_+}{8}.
 \tag{2}
\]

On every complex coordinate disk of radius \(\delta/2\) centered at a point
with imaginary one-norm at most \(\delta/4\), Cauchy's inequality gives
\(|\partial_\rho K|\le2M_K/\delta\). Integration along the imaginary line
segment therefore proves

\[
 |K_{j,\mu\nu}(x+iy)-K_{j,\mu\nu}(x)|
 \le\frac{2M_K}{\delta}|y|_1
 \le\frac\alpha{1444}
 \quad (|y|_1\le\delta_+).
 \tag{3}
\]

In particular

\[
 \operatorname{Re}\left(K_{j,\mu\nu}(x+iy)-\frac\alpha{722}\right)
 \ge\frac\alpha{1444}>0.
 \tag{4}
\]

Take the analytic square root positive on the positive real axis. It follows
that \(\sqrt{K_{j,\mu\nu}-\alpha/722}\) is a single periodic analytic
function on this whole strip. It is real and even on real momenta and obeys

\[
 \left|\sqrt{K_{j,\mu\nu}(k)-\alpha/722}\right|
 \le\sqrt{M_K+\alpha/722}.
 \tag{5}
\]

With the source convention \(K(k)=\sum_zK(z)e^{-ik\cdot z}\), its complete
infinite-lattice Fourier coefficients are real and even. Shifting each
coordinate contour by \(\delta_+/8\) in the sign of the corresponding
integer coordinate gives

\[
 \left|\bigl(\sqrt{K_{j,\mu\nu}-\alpha/722}\bigr)(z)\right|
 \le\sqrt{M_K+\alpha/722}\ e^{-\sigma_+|z|_1}.
 \tag{6}
\]

No spectral mode or field coordinate is removed. This is a scalar analytic
function of the existing full reference symbol.

## 2. The complete compact action and its exact lower bound

For the plaquette \(W_{x,\mu\nu}\), retain
\(f_{x,\mu\nu}=-i(W_{x,\mu\nu}-W_{x,\mu\nu}^{\dagger})\) and the
complete reversal-symmetric paths \(P_{x,z}\) of the source note. On a torus
every integer \(z\) is still summed and its path still winds through the
periodic links. For each plaquette orientation, the following matrix is
Hermitian on every real compact field:

\[
 \sum_{z\in\mathbb Z^4}
 \bigl(\sqrt{K_{j,\mu\nu}-\alpha/722}\bigr)(z)
 P_{x,z}f_{x+z,\mu\nu}P_{x,z}^{\dagger}.
 \tag{7}
\]

Absolute convergence follows from (6), \(\|f\|\le2\), and unitarity of
the *full* transport. The proposed positive reference is specified exactly by

\[
\begin{split}
 S_j^+(U)={}&\frac\alpha{2888}
                 \sum_{x,\mu<\nu}\operatorname{Tr}(f_{x,\mu\nu}^2)\\
 &+\frac14\sum_{x,\mu<\nu}\operatorname{Tr}\!\left(\left[
    \sum_{z\in\mathbb Z^4}
    \bigl(\sqrt{K_{j,\mu\nu}-\alpha/722}\bigr)(z)
    P_{x,z}f_{x+z,\mu\nu}P_{x,z}^{\dagger}\right]^2\right)\\
 &+2\sum_{x,\mu<\nu}
          \left(1-\frac12\operatorname{Tr}W_{x,\mu\nu}\right)^2.
\end{split}
 \tag{8}
\]

The trace in the middle line is the trace of the square of the entire
Hermitian matrix in (7), not the square of its trace. All terms are gauge
invariant and real. All signs of the Fourier coefficients are retained.

The SU(2) identity used in the source note gives, writing only in this
calculation \(w=\operatorname{Tr}W/2\),

\[
 \frac14\operatorname{Tr}[-i(W-W^\dagger)]^2=2(1-w^2),
 \qquad S_W(U)=4\sum_p(1-w_p).
 \tag{9}
\]

Subtract \((\alpha/722)S_W\) from (8). The result is the exact identity

\[
\begin{split}
 S_j^+(U)-\frac\alpha{722}S_W(U)
 ={}&\frac14\sum_{x,\mu<\nu}\operatorname{Tr}\!\left(\left[
    \sum_z\bigl(\sqrt{K_{j,\mu\nu}-\alpha/722}\bigr)(z)
    P_{x,z}f_{x+z,\mu\nu}P_{x,z}^{\dagger}\right]^2\right)\\
 &+2\left(1-\frac\alpha{722}\right)\sum_p(1-w_p)^2\ \ge0.
\end{split}
 \tag{10}
\]

Thus, for every compact gauge field, every compatible finite volume and
every depth,

\[
 \boxed{S_j^+(U)\ge\frac\alpha{722}S_W(U)\ge0.}
 \tag{11}
\]

This lower bound does not assume small curvature. Fundamental center
plaquettes, arbitrary winding fields, and all topological sectors remain
in the domain. For a center plaquette \(W=-1\), the last term of (8) is
eight; the fact that \(f=0\) there therefore does not erase its action.

## 3. Exact initial action and every flat-background Hessian

At depth zero \(K_{0,\mu\nu}=1\). Its square-root convolution consists
only of the zero-displacement coefficient \(\sqrt{1-\alpha/722}\).
Hence the first two lines of (8) sum to \(\tfrac14\sum\operatorname{Tr}f^2\).
Using (9), without an expansion,

\[
 \boxed{S_0^+(U)=S_W(U)\qquad\text{for every compact }U.}
 \tag{12}
\]

At a flat field, \(f=0\); a variation of a connecting transport multiplies
this zero matrix and cannot enter the quadratic term. On the infinite cover,
flat transport depends only on the endpoints, so the two complete covariant
square-root convolutions compose. Periodic winding words preserve this
identity with arbitrary commuting holonomies. In momentum space the
orientation multiplier is exactly

\[
 \frac\alpha{722}
 +\left(\sqrt{K_{j,\mu\nu}(k)-\alpha/722}\right)^2
 =K_{j,\mu\nu}(k).
 \tag{13}
\]

The complete Hessian of (8) at every flat background is consequently
\(\operatorname{curl}^{\dagger}K_j\operatorname{curl}=H_j\), with the
same flat zero directions, every color direction, every momentum alias
and the actual repeated block noise. This construction is not a reset to
the nearest-neighbor Wilson Hessian at later steps.

## 4. Explicit complete local coefficient bound

Expanding the middle line of (8) gives two full transport paths and two
plaquette matrices for every pair \(y,z\). Its four Wilson words have
total absolute coefficient at most

\[
 2\left|\bigl(\sqrt{K_j-\alpha/722}\bigr)(y)
          \bigl(\sqrt{K_j-\alpha/722}\bigr)(z)\right|.
 \tag{14}
\]

The complete connected support has a path-length bound
\(2(|y|_1+|z|_1)+8\). At most that many translated basepoints can place
one specified root on it. The six orientations and (6) therefore give,
for \(0<2a<\sigma_+\), the rooted absolute word sum

\[
\begin{split}
 &12(M_K+\alpha/722)e^{8a}
   \sum_{y,z\in\mathbb Z^4}
      \left[2(|y|_1+|z|_1)+8\right]
      e^{-(\sigma_+-2a)(|y|_1+|z|_1)}\\
 &\hspace{20mm}+(48\alpha/722+192)e^{8a}.
\end{split}
 \tag{15}
\]

The final term retains both the local \(f^2\) term and the Wilson
quartic correction, including their scalar terms. If
\(q=e^{-(\sigma_+-2a)}\), the double lattice sum is exactly

\[
 \frac{32q(1+q)^7}{(1-q)^9}
      +8\left(\frac{1+q}{1-q}\right)^8.
 \tag{16}
\]

This follows by differentiating the product of eight one-dimensional
geometric series. Periodic coincidences only reduce the distinct support
size; winding multiplicities remain in the sum. All constants are
independent of volume and depth.

At complex Pauli-coordinate radius \(s\) around any compact field, a word
of length \(\ell\) has coefficient majorant \(e^{3s\ell/2}\). Thus (15)
also bounds every analytic coefficient if its exponential is replaced by
\(e^{8a+12s}\), its decay by
\(e^{-(\sigma_+-2a-3s)(|y|_1+|z|_1)}\), and the final term by
\((48\alpha/722+192)e^{8a+12s}\), provided \(2a+3s<\sigma_+\).
Inverse words are analytically continued by inverse words, not complex
conjugation of their arguments. No Taylor degree is dropped.

## 5. Exact difference from the previous curved reference

The source reference covariantizes \(K_j\) itself. Formula (8) instead
covariantizes its square root and then squares that operator. These
operations agree on flat fields and need not agree on curved fields.

By convolution of the complete Fourier coefficients, the difference of
their quadratic-in-curvature pieces is exactly a sum with coefficients
\(\bigl(\sqrt{K_j-\alpha/722}\bigr)(y)
  \bigl(\sqrt{K_j-\alpha/722}\bigr)(y+t)\), multiplying

\[
 \frac14\operatorname{Tr}\!\left[
 f_{x,\mu\nu}\left(
 P_{x,-y}P_{x-y,y+t}f_{x+t,\mu\nu}
 P_{x-y,y+t}^{\dagger}P_{x,-y}^{\dagger}
 -P_{x,t}f_{x+t,\mu\nu}P_{x,t}^{\dagger}\right)\right].
 \tag{17}
\]

All integers \(x,y,t\) are summed with the original torus convention.
The first two transports and the last transport have the same endpoints.
Their discrepancy is a contractible loop on the infinite cover. Sorting
its coordinate steps and canceling inverse neighbors fills it with at
most \(4(|y|_1+|y+t|_1)^2\) elementary plaquettes. Adjacent swaps are
exact noncommuting plaquette identities; no Abelianization is used.

For a background with \(\sup_p\|1-W_p\|\le\epsilon\), unitary
telescoping therefore bounds the difference between those two transports
by \(4\epsilon(|y|_1+|y+t|_1)^2\). The Hilbert–Schmidt inequality
and \(2ab\le a^2+b^2\) yield the fully summed estimate

\[
\begin{split}
 |S_j^+(U)-S_j(U)|
 \le{}&2\epsilon(M_K+\alpha/722)
 \sum_{y,z\in\mathbb Z^4}(|y|_1+|z|_1)^2
                  e^{-\sigma_+(|y|_1+|z|_1)}\\
 &\times\sum_{x,\mu<\nu}\|f_{x,\mu\nu}\|_{\mathrm{HS}}^2.
\end{split}
 \tag{18}
\]

This is a deterministic curvature bound; it is not a bound on a
normalized partition-function ratio.

Around any flat field, each summand in (17) starts at total link degree
three: both curvature factors vanish at the center, and the two
transports agree there. Using the complete word coefficient majorant
and \(e^t-1-t-t^2/2\le t^3e^t/6\), its rooted Taylor norm obeys

\[
\begin{split}
 \|S_j^+-S_j\|_{a,s}
 \le{}&\frac{27}{2}(M_K+\alpha/722)s^3e^{8a+12s}\\
 &\times\sum_{y,z\in\mathbb Z^4}
 [2(|y|_1+|z|_1)+8]^4
 e^{-(\sigma_+-2a-3s)(|y|_1+|z|_1)}.
\end{split}
 \tag{19}
\]

Here the norm is the rooted complete absolute word/Taylor coefficient
norm used in (15), with weight \(e^{a|Y|}\) and full fine-link radius
\(s\); there is no restriction on a spinor component or physical source.
For \(2a+3s\le\sigma_+/2\) the lattice sum has a common finite bound.
At \(s=g^{7/8}\), division by \(g^2\) gives an explicit constant times
\(g^{5/8}\). This last assertion is restricted to the stated flat-center
analytic norm. It does not make the same small-remainder assertion about
an arbitrary curved center at fixed curvature as \(g\) tends to zero.

## 6. The complete physical density remains unchanged

For the original factorization with complete Majorana field \(\lambda\)
and complete interaction \(V_j\), the exact identity is

\[
\begin{split}
 &\exp\left[-\frac{S_j}{g^2}
       -\frac12\lambda^TCD_j^{\rm cov}\lambda+V_j\right]\\
 &\quad=
 \exp\left[-\frac{S_j^+}{g^2}
       -\frac12\lambda^TCD_j^{\rm cov}\lambda
       +V_j+\frac{S_j^+-S_j}{g^2}\right].
\end{split}
 \tag{20}
\]

It holds before all compact and Berezin integrals, for every source
coefficient and every sector, with no Jacobian or normalization change.
The actual normalized gauge block and the entire Majorana kernel are
untouched. The new reference becomes useful only together with a bound
on the *complete* changed interaction in (20).

The result supplies global gauge-reference coercivity at every depth.
It does not supply an all-background fine-fermion gap at later depths,
relative vacuum cancellation for curved coarse fields, connected compact
activities, or next-step membership of actual interacting outputs. Those
are still separate missing estimates in C12–C17. In particular this
reference theorem is not used to revise C11's already credited statement
or to turn C12 into a conditional completion.

## 7. The entire averaged compact fiber at every reference depth

The actual averaged-kernel energy \(V_g\) of
[averaged_compact_coercivity.md](../compact/averaged_compact_coercivity.md)
is nonnegative on its whole compact domain. Its unshifted coercivity holds
for every retained coarse field, with its exact staircase refinement \(E\).
Since \(0<\alpha/722<1\), combining that theorem with (11) gives

\[
\begin{split}
 S_j^+(U)+\sum_{X,\mu}V_g(X,\mu;U,\bar U)
 &\ge\frac\alpha{722}\left(S_W(U)+\sum_{X,\mu}V_g\right)\\
 &\ge\frac\alpha{1230288}
             \sum_{e\notin\mathrm{forest}}\|U'_e-E(\bar U)_e\|^2\\
 &\ge\frac\alpha{1230288\pi^2}
             \sum_{e\notin\mathrm{forest}}|u_e|^2,
 \qquad1230288=722\cdot1704.
\end{split}
 \tag{21}
\]

The constant is independent of depth, volume and coarse field. This is an
unshifted bound for the complete gauge reference plus its actual normalized
kernel potential. It does not subtract the curved background action, bound
a relative normalized probability, or estimate the changed interaction in
(20). In particular it neither changes the Gaussian covariance already
proved in (13) nor replaces the physical density by the positive reference.
