# Full history Hessian: a depth-uniform mixed-level inverse bound

Human operator: Li Botao. AI author: ChatGPT GPT-6 Astra Pro,
agent quartic_reference_review. Date: 24 November 2026
(America/Los_Angeles). Issue 68; Wilson–Majorana C15 continuation.

Inputs: the reviewed nonlinear-reference proof at
9936bbf2469acf8295cfacbb925a3bef6c35e0a1; PR53 at
092c9c7f927597f95352c0433c7549a3b147bb6f; PR93 scientific proof
0990c20ef270141628cdc9ca697c9189cbf3075d.
The later PR53 head 05fda723b741d38b10bd35a4e7535faa35cd4eb5
was compared with the pinned input; none of the imported gauge or
history files changed.

## 1. The complete classical quadratic form

Keep the compact classical action and the invertible nested forest
coordinates of the earlier nonlinear-reference proof. Its internal
Hessian, denoted by H below, acts on every independent nonforest Pauli
coordinate at all levels. The original gauge-orbit coordinates and Haar
integrals remain separate exact factors of that invertible coordinate
change. No inverse is asserted on redundant gauge-orbit directions.

Use the full tangent fields \(A_i\), the original 81-path linear mean
\(B\), and residuals \(r_i=A_i-BA_{i-1}\), as in PR53
[normalized_history_hessian.md](inputs/pr53_normalized_history_hessian.md), Git blob
08ca9cdd30a2344023b9245ffccded14507944ad.
The terminal tangent is fixed at zero. The full classical quadratic form is
\[
 \mathcal Q_0(A)
 =\frac12\left[
 \|dA_0\|_2^2+\sum_{s=1}^j\|r_s\|_2^2
 \right]
 =\frac12\,w^THw.                                      \tag{1}
\]
Here d is the source's plaquette coboundary. Every norm is the original
unnormalized square sum on its own lattice, with all orientations and
three Pauli colors. There is no rescaling of a physical source or of the
next-input norm.

The center is a kernel-compatible flat history: the nested staircase
of a flat terminal field, or its compatible full gauge transform.
Every fundamental plaquette is identity, and all 81 mean paths at
each transition equal that transition's outgoing link. Thus every
classical transition cost vanishes at the center. Arbitrary compatible
global holonomies are retained; independent flat layers with a
nonzero interlevel mismatch are not asserted here.
On the integer cover use parallel color frames; every
transport in the estimates is unitary. The incidence bounds below apply
unchanged before periodization, with all winding multiplicities.

## 2. A sharp improvement of the earlier coercivity budget

The complete contour estimate, equation (3) of the pinned Hessian note,
gives at every level i
\[
 \|dA_i\|_2
 \le \|dA_0\|_2+
       \sqrt{24}\sum_{s=1}^i3^{-(i-s)}\|r_s\|_2 .
                                                               \tag{2}
\]
Cauchy–Schwarz includes precisely the preceding residuals:
\[
 \|dA_i\|_2^2
 \le \left(1+24\sum_{s=1}^i9^{-(i-s)}\right)
       \left[\|dA_0\|_2^2+\sum_{s=1}^i\|r_s\|_2^2\right]
 = (28-27\cdot9^{-i})
       \left[\|dA_0\|_2^2+\sum_{s=1}^i\|r_s\|_2^2\right].
                                                               \tag{3}
\]
The outgoing residual \(r_{i+1}\) is absent from the second factor.
Since \(28-27\cdot9^{-i}\ge1\), adding that residual proves
\[
 \|dA_i\|_2^2+\|r_{i+1}\|_2^2
 \le(28-27\cdot9^{-i})\,w^THw.                    \tag{4}
\]

The exact one-step compact forest bound, retained in equation (7a) of
the reviewed [grouped-history note](inputs/pr71_grouped_history_complement.md), is
\[
 \sum_{e\ {\rm nonforest}}
 \|U'_{i,e}-E(U_{i+1})_e\|^2
 \le1704\left[S_W(U_i)+
       \sum_e4\left(\sqrt{\det M_e}
                -\operatorname{Tr}(U_{i+1,e}^{-1}M_e)/2\right)\right].
                                                               \tag{5}
\]
Its source is the classical normalized-kernel limit at fixed compact
history. At a flat history the Pauli tangent expansions are
\[
 [\,\|U'_{i,e}-E(U_{i+1})_e\|^2\,]_2=|w_{i,e}|^2/4,\qquad
 [S_W(U_i)]_2=\|dA_i\|_2^2/2,\qquad
 \left[\sum_e4(a_e-q_e)\right]_2=\|r_{i+1}\|_2^2/2 .
\]
Consequently (5), including all coordinates, gives
\[
 \boxed{\quad
 \|w_i\|_2^2
 \le3408\bigl(\|dA_i\|_2^2+\|r_{i+1}\|_2^2\bigr)
 \le3408(28-27\cdot9^{-i})\,w^THw .
 \quad}                                                       \tag{6}
\]
Every step is valid at a flat center with nontrivial holonomies, because
the flat background changes only the unitary parallel transports.

Summing (6) yields the explicit Euclidean inverse bound
\[
 \boxed{\quad
 H\ge
 \frac{I}{3408[\,28j-(243/8)(1-9^{-j})\,]},
 \qquad
 \|H^{-1}\|_{2\to2}
 \le3408[\,28j-(243/8)(1-9^{-j})\,]
 <95424\,j .
 \quad}                                                       \tag{7}
\]
For example, the displayed constant is 3408 at depth one and 88608
at depth two. It replaces the earlier exponential flat-Hessian budget.
It is a statement about the flat Hessian; it does not replace the
curved compact relative-action constant in the earlier global-minimum
comparison.

## 3. A genuinely depth-independent inverse estimate

Let f be an arbitrary full internal force, separated only by its
existing level labels, and solve \(Hw=f\). From (6),
\[
 \|w_i\|_2
 \le\sqrt{3408(28-27\cdot9^{-i})}\,(w^THw)^{1/2}.
\]
Pair the full equation with w:
\[
 \begin{split}
 w^THw
 &=\sum_{\ell=0}^{j-1}\langle f_\ell,w_\ell\rangle\\
 &\le (w^THw)^{1/2}
     \sum_{\ell=0}^{j-1}
       \sqrt{3408(28-27\cdot9^{-\ell})}\,\|f_\ell\|_2 .
 \end{split}
\]
The zero-energy case has w=0 by (7); otherwise divide by its square
root. This proves the full blockwise estimate
\[
 \boxed{\quad
 \|(H^{-1}f)_i\|_2
 \le3408\sqrt{28-27\cdot9^{-i}}
       \sum_{\ell=0}^{j-1}
          \sqrt{28-27\cdot9^{-\ell}}\,\|f_\ell\|_2 .
 \quad}                                                       \tag{8}
\]
In particular,
\[
 \boxed{\quad
 \max_{0\le i<j}\|(H^{-1}f)_i\|_2
 \le95424\sum_{\ell=0}^{j-1}\|f_\ell\|_2 .
 \quad}                                                       \tag{9}
\]
This is a full inverse from level-summed spatial square norms to the
largest level spatial square norm. Its constant is independent of
depth, volume, and flat holonomy. It is an auxiliary analytic estimate;
the original terminal norm and every physical source radius remain
unchanged.

For any positive numerical level weights with sum at most one, (6)
also gives
\[
 \sum_i \text{weight}_i\,\|w_i\|_2^2
 \le95424\,w^THw.                                      \tag{10}
\]
This uses a pairing between a weighted space and its dual. It is not
a claim that similarity reweighting changes the spectrum of H.

## 4. The Euclidean depth loss is present in the full operator

[sharp_history_rayleigh.md](sharp_history_rayleigh.md) constructs a
periodic real test vector in the full internal coordinate space. Its
fine lattice has period \(3^j\) in all four directions and its terminal
lattice has one site in every direction. All actual linear transitions
are zero, and the terminal tangent is exactly zero. The field has two
real Pauli colors whose directions vary with position.

Let the quotient in that note be the exact Rayleigh quotient of this
test vector. It obeys
\[
 \frac{3}{14j}
 \le\frac{w^THw}{\|w\|_2^2}
 \le\frac{2\pi^4}{243j},
 \qquad
 \lim_{j\to\infty}j\,\frac{w^THw}{\|w\|_2^2}=\frac3{14}.
                                                               \tag{11}
\]
Hence the smallest eigenvalue of the complete independent-coordinate
Hessian satisfies
\[
 \boxed{\quad
 \frac{1}{3408[\,28j-(243/8)(1-9^{-j})\,]}
 \le\lambda_{\min}(H)
 \le\frac{2\pi^4}{243j}.
 \quad}                                                       \tag{12}
\]
The lower inequality applies on every compatible flat torus; the upper
inequality applies to the explicit sequence of tori and test vectors.
It disproves a positive Euclidean gap uniform simultaneously in depth
and volume for this classical history Hessian.

For any invertible diagonal level weighting, the similar matrix
\(WH^{-1}W^{-1}\) has the same eigenvalues. Every induced operator norm
of it is therefore at least \(1/\lambda_{\min}(H)\). Similarity
reweighting alone cannot produce a depth-independent inverse bound in
one and the same norm. The different domain and range in (9) avoid
that false requirement.

This is a witness against a uniform estimate on the full operator. It
does not replace that operator by a symmetry sector or remove its
other modes.

## 5. What is now needed by the nonlinear fixed point

The new inverse estimate supplies a concrete summability target.
For every full internal force, the complete geometric sum gives
\[
 \max_i\|(H^{-1}f)_i\|_2
 \le11928(1-9^{-j})
       \max_{0\le\ell<j}\left[9^{j-\ell}\|f_\ell\|_2\right],
 \qquad
 \sum_{i=0}^{j-1}9^{i-j}=\frac{1-9^{-j}}8.          \tag{13}
\]
This is an exact consequence for every force. A depth-independent
bound on the weighted maximum for the actual nonlinear residual is
still required for a uniform nonlinear fixed point.

The remaining nonlinear estimate must establish that summability
for the actual full minimizing history, together with a spatially
rooted supported coefficient bound. The prior volume-uniform
fixed-depth theorem gives neither the needed backward scale decay
nor a uniform rooted version of (9). A global spatial square norm
cannot be silently substituted for the original local next-input
norm. At a nonzero terminal field, a whole-compact-fiber comparison
also remains necessary to identify the analytic stationary branch
with the global minimum uniformly in depth.

PR93 supplies a complete fermion inverse on an intrinsic domain
with curvature and interlevel discrepancies at their own squared
spacings. Its matrix is the lifted Majorana operator, not H.
The present calculation neither assumes a comparison between these
two operators nor alters the source radii in that theorem.
Its intrinsic geometry identifies a useful target domain for the
actual minimizing history; it does not prove that the minimizer
lies there.

## 6. The positive finite-width correction is retained separately

At a common width g, divide the full normalized quadratic action by
its common stiffness \(g^{-2}\). The pinned PR53 formula then adds
\[
 \frac12\sum_{\ell=1}^j
 \kappa_\ell\,\operatorname{Var}_r p_r(A_{\ell-1}),
 \qquad
 \kappa_\ell=1-(\log Z)'(4/g^2)>0
                                                               \tag{14}
\]
to the classical quadratic form. Every level has this same value of
\(\kappa_\ell\). This statement is restricted to the common width;
unequal widths retain their distinct stiffness factors in the original
source formula. Here the original Haar measures are held fixed while
the action is differentiated. If those measures are rewritten in local
Lebesgue coordinates, their separate coordinate Jacobians are not part
of this Hessian. The positive term in (14) comes from the exact Haar
normalizer of the kernel. The resulting Hessian is at least H. Thus (7)–(9)
remain valid for its inverse, by the same form comparison and
energy-pairing proof.

The upper Rayleigh bound in (11) is specifically classical and is
not an upper bound for this larger finite-width Hessian. A
depth-independent Euclidean gap from (14) would require a new
multiscale coercivity estimate. One cannot simply bound the coarse
curvature by the path variance: the exact staircase has zero path
variance while its coarse curvature can be nonzero. No finite-width
uniform-gap claim is made here, and no normalizer term is discarded
from the physical density.

The companion [exact finite-width calculation](finite_width_slow_history.md)
evaluates (14) on the complete slow-history vector. Its additional
Rayleigh contribution lies between \(\kappa/126\) and
\(49\kappa/864\), and the whole finite-width quotient tends to
\(2\kappa/63\) at fixed positive g. Thus the exhibited classical
mechanism is removed on that vector; a full spectral lower bound is
still not inferred.

## 7. Verification and credit

The companion exact program verifies every one of the 324 linear
81-path words, all 324 fine links, all 80 forest links and all 486
plaquette curls in the universal block test. It derives the forest
square polynomial without a small-momentum expansion. Exact
cyclotomic reduction verifies both terminal amplitudes vanish at
depths one through six; the scale identities are proved for every
depth in the accompanying note.

This is new all-depth linear analysis toward the original nonlinear
reference problem. It does not close the depth-uniform nonlinear
chart or C15. No milestone change is requested.

