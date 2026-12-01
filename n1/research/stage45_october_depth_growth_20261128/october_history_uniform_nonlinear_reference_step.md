# Uniform compact relative estimate for an October step with the positive reference

Use the compact curvature reference \({\cal R}_j\) of [the companion note](october_history_positive_curvature_reference.md), with its uniform constants and exact flat quadratic form. In this note the fine input gauge action is **this prescribed reference**. The coarse kernel is the original complete tagged ratio-three October kernel. Let \(V\) have small intrinsic curvature \(\delta\), with arbitrary holonomies. In the original centered rooted forest put \(U=E(V)\exp(iu\cdot\sigma/2)\) on the full compact principal domain, with the other forest links fixed. Write \(G_{\mathrm{tag}}(u;V)\) for \({\cal R}_j(U)\) plus the sum of the exact positive tag penalty prices, all with the common \(g^{-2}\) factored out. Penalty coefficients have the fixed positive bounds.

There are constants, independent of \(j\), volume and holonomy, giving a unique small real stationary point \(v=v_j(V)\), \(\|v\|_\infty\le C\delta\), of the common smooth branch. It is a common compact global minimizer for all actual tag evaluations. For each complete tag assignment and each compact principal history in that one step,
\[
 c\|u-v\|_2^2\le G_{\rm tag}(u;V)-G_{\rm sm}(v;V)
                             \le C\|u-v\|_2^2 .               \tag{1}
\]
The same bounds on the relative exponent hold after summing bond tags at fixed site tags, with their exact weights. The stationary Hessian and its inverse and inverse square root have uniform exponentially weighted row and column bounds in one-step cells. This proves a uniform **nonlinear reference gauge admission** estimate. The theorem does not assert the actual scalar output of an earlier step belongs to this input family.

## Difference squares of the compact reference

Use the positive square representation
\[
 {\cal R}_j(U)=\|A(U)\|_2^2+a_{\rm s}\|P(U)\|_2^2,\qquad
 A(U)={\cal W}_j^U F_{\rm c}(U),\quad P(U)_p=\operatorname{price}(U_p)
\]
from the companion note. Increase its fixed stabilizing coefficient \(a_{\rm s}\) once as below. This preserves the exact flat Hessian, as the stabilizer begins in quartic degree. Let \(U_*=E(V)\exp(iv\cdot\sigma/2)\) for any small \(v\) in the common smooth chart, \(w=u-v\), and \(D=\delta+\|v\|_\infty\). All baseline faces have fundamental distance \(O(D)\) from identity, by the staircase property and finite local Lipschitz bounds. Thus \(F_{\rm c}(U_*)\) and \(A(U_*)\) have uniform sup bound \(C D\), while \(P(U_*)\) has sup bound \(C D^2\).

Set \(f=F_{\rm c}(U)-F_{\rm c}(U_*)\), and \(B=\{p:P(U)_p>\tau\}\) for the fixed good threshold in the reference proof. The same cutoff localization proof in that note applies to any bounded face vector \(f\) on the finite periodic cover. It gives
\[
 \|{\cal W}_j^U f\|^2\ge c_0\|f\|^2-C_0\|f\|_\infty^2\,\#B .
\]
Indeed all good comparison boxes have a uniform lower operator bound; the sum of cutoff \(\|f\|^2\) on bad boxes costs at most the displayed term; the commutator bound is uniform. Here the clipped logarithms make \(\|f\|_\infty\) uniformly bounded.

The difference
\[
 \Delta A={\cal W}_j^U f+
                   ({\cal W}_j^U-{\cal W}_j^{U_*})F_{\rm c}(U_*)
\]
has its second term bounded in \(2\)-norm by \(C D\|w\|_2\). To check this, telescope the actual transporter along each path. For each changed unitary link its norm difference is at most \(C|w_e|\), on the full principal domains. On a cover path the changes cost at most their sum, including repeats. Exponentially summable path coefficients bound both absolute rows and columns of the resulting linear majorant: assigning any intermediate link to a root costs only the four-dimensional polynomial placement count at the full path length. Multiply the majorant by the baseline \(O(D)\) sup norm. Applying \(\|x+y\|^2\ge\frac12\|x\|^2-\|y\|^2\) gives a bound for \(\|\Delta A\|^2\) with the same rough count and a new \(-C D^2\|w\|_2^2\) term.

On a good face the clipped logarithm is principal, and both face values are in a common small intrinsic chart. It is bi-Lipschitz there, so \(f_p\) controls the matrix chord difference \(\|U_p-(U_*)_p\|\). On each rough face \(|\Delta P_p|\ge\tau/2\) by the small baseline price; the compact chord is at most two. Thus one fixed sufficiently large \(a_{\rm s}\) both pays the rough count and supplies a positive lower bound for these rough chord squares. We conclude
\[
 \|\Delta A\|_2^2+a_{\rm s}\|\Delta P\|_2^2
 \ \ge\ c_1\sum_p \|U_p-(U_*)_p\|^2
                                        -C_1D^2\|w\|_2^2 .     \tag{2}
\]
All comparisons are uniform in the reference depth \(j\).

## Taylor estimate and exact tagwise stationarity

Along the real segment \(v+t w\) inside the convex principal angle domain, each summand of \(A(U)_x\) has globally bounded smooth derivatives as a function of its path link variables and its single clipped face. Its second derivative along the segment is bounded by its exponentially decaying path coefficient times
\(C(\sum_{e\ {\rm on\ declared\ path\ and\ face}}|w_e|)^2\).
Products and inverse links stay compact unitary there, and clipping is smooth on the full real group. Sum over path lengths, placements and output anchors. Bounded polynomial incidence at each length and Cauchy–Schwarz on the path give
\[
 \sum_x|\Delta A_x-dA_x(v)[w]|\le C\|w\|_2^2,\qquad
                      \|\Delta A\|_2\le C\|w\|_2 .
\]
For the second estimate telescope once and apply the same weighted row and column count. The local smooth price defect \(P\) obeys both bounds by finite incidence. In the square identity
\[
 \|A(U)\|^2-\|A(U_*)\|^2-d(\|A\|^2)(v)[w]
   =\|\Delta A\|^2+
      2\,\mathrm{Re}\langle A(U_*),\Delta A-dA(v)[w]\rangle
\]
the final term costs at most \(C D\|w\|_2^2\) by the baseline sup norm. The price square has the same bound, with baseline sup norm \(C D^2\). Thus (2) controls the full relative reference energy after its smooth linear term is subtracted.

The exact October penalty differences are the original unitary defects \(X_e=V_e-Q^{\rm g}_e(U;t)\). The reference defect \(X_e(U_*)\) and its smooth derivative are common over the tags. As in [the original relative stability proof][coercivity], the Taylor remainder in each defect is bounded by its local squared angle difference in the small patch, and by the same quantity on rough supports using compactness and the fixed nonzero smooth-branch threshold. Its baseline size \(O(D)\) then gives the uniform \(C D\|w\|_2^2\) error in the sum of squared terms. The same proof gives the actual tagwise relative one-step forest inequality
\[
 \|w\|_2
 \le C\left[
    \left(\sum_p\|U_p-(U_*)_p\|^2\right)^{1/2}
                  +\|\Delta X\|_2+D\|w\|_2\right].
\]
This inequality uses only the original geometry of the coarse/fine rooted forest and predictor; it does not assume a Wilson form for the input scalar density. For sufficiently small fixed \(D\), absorb the final term and use (2). This gives positive lower and uniform upper bounds for the full \(G_{\rm tag}\) after subtracting its common smooth constant and linear Taylor terms, for every actual tag.

At \(v=0\), using the last inequality on infinitesimal smooth variations bounds the coherent Hessian away from zero, uniformly in \(j,V\). Its upper spectral interval and its weighted row/column bounds follow from the analytic coefficient locality of \({\cal R}_j\) and the fixed patch derivatives of the smooth prediction terms. The gradient at zero has sup norm \(O(\delta)\), by the baseline sizes and their uniformly summable first derivatives. A fixed-Hessian contraction gives the real small stationary solution: the Hessian inverse has uniform weighted rows by the uniform gap and exponential conjugation argument, and its local third derivative norm bounds the Lipschitz error by a fixed constant times the radius. Thus the contraction works on radius \(C\delta\), for small fixed intrinsic curvature independent of \(j\). At this \(v\), the common linear terms vanish, yielding (1) globally for all tags. The lower bound implies uniqueness in the compact principal chart, apart from its irrelevant boundary coordinate identifications which are outside the strict minimizer. Summing the bond tags is a normalized average at each fixed site-tag choice, so their relative bounds with common baseline are preserved. Site weights may still vanish.

The stationary Hessian has the same uniform gap by (1) in the small smooth branch and its uniform weighted rows from the analytic coefficient estimate. A fixed contour around its positive interval gives the weighted inverse and inverse square root as in [PR 201][linear]. This controls the prescribed reference gauge input, not the full exact interacting density produced by an earlier block. Applying it as part of a repeatable physical step still requires a uniform estimate on that density's opposite scalar compensation, its nonlocal rough remainder, and the original Majorana/source interaction parameters.

[coercivity]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/186
[linear]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/201
