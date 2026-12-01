# A grouped pin gap for the bare Wilson input

Use the exact \(k\)-step ratio-three history on a fine torus of side divisible by \(L=3^k\). The fine fermions are periodic in space and antiperiodic in time. Write \(U_j\) for the gauge field at level \(j\), with the common endpoint frames of the original normalized gauge kernel, and let
\[
 Q_H=Q_3(U_{k-1})\cdots Q_3(U_0),
 \qquad
 A_H(m)=D_W(U_0,m)+\frac{2}{L-1}Q_H^\dagger Q_H .
\]
The exact Gaussian grouping gives this \(A_H\), before integrating the gauge history, with the complete fermion contact and retained source map. The contact after \(k\) steps is \(c_k=(1-L^{-1})/2\): Gaussian composition gives \(c_{j+1}=(1+c_j)/3\) because each \(Q_3\) is a coisometry, and the fine-input coefficient is \(L^{-1/2}\). Thus the pin coefficient is \(L^{-1}/c_k=2/(L-1)\) before performing any fine fermionic inverse. Here the starting operator is the bare Wilson operator, rather than the general evolved covariant kernel. [Exact grouping and history conventions][grouped] · [Bare Wilson form][bare]

Let \(\delta\) bound \(\|I-U_{0,p}\|\) in the fundamental representation at every fine plaquette. Let \(\epsilon\) bound the difference, in the same representation, between each \(U_{j+1}\) edge and the straight three-link \(U_j\) path with the same endpoints, for \(0\le j< k-1\). For \(k=1\) take \(\epsilon=0\). The following bounds hold on that deterministic history set:
\[
 4L\epsilon+33L^2\delta\le\tfrac12
 \quad\Longrightarrow\quad
 \operatorname{Re} A_H(m)\succeq\left(\operatorname{Re}m+\frac{1}{8L^2}\right)I .
 \tag{1}
\]
In particular the complete inverse has norm at most \(16L^2\) for \(|m|\le1/(16L^2)\). This polynomial sufficient condition only concerns the grouped bare-operator gap. The [existing curved grouped mean][grouped] gives additional source norms and estimates for a more general evolved input with its own hypotheses.

Conversely, for every \(k\ge2\) there are legal compact histories with every plaquette exactly flat at every level and
\[
 \epsilon=2\sin\!\left(\frac{\pi}{L-3}\right)\le \frac{2\pi}{L-3}
\]
for which \(A_H(0)\) has at least eight complex zero modes. Thus a positive gap through zero mass on this history class cannot permit a straight-link difference parametrically larger than \(L^{-1}\), even under an exact flatness assumption. Equation (1) gives the same order in \(L\) for a sufficient straight-link tolerance when \(\delta=0\).

## Uniform invertibility on the stated domain

Choose the fine coordinate-ordered tree frame in each \(L^4\) block and apply the corresponding frame at every intermediate root. Put the antiperiodic seam between group blocks. All paths and bonds internal to a group block have trivial spin seam signs.

An internal fine link in this frame is a loop made from two coordinate-ordered paths and the link. The two paths differ by translating one coordinate step across the later coordinate segments. This trades that step past at most \(3(L-1)\) other edges, each trade introducing one elementary face. The resulting loop is a product of conjugates of those faces or their inverses. Therefore internal fine links have fundamental deviation from identity at most \(3(L-1)\delta\). The adjoint deviation is at most \(6L\delta\), since the difference of two adjoint transports is bounded by twice the difference of the two fundamental matrices. The argument leaves all interblock holonomies unrestricted.

A level-\(j\) edge, measured against the full fine straight path of length \(3^j\), differs by at most
\(\epsilon(3^j-1)/2\) in the fundamental norm. This follows by the three-factor unitary telescope at each refinement. Every composed \(Q_H\) transport uses at most eight links at each level \(0,\ldots,k-1\). Its unfolded history path has fine length at most \(8\sum_{j=0}^{k-1}3^j=4(L-1)\). All such paths stay inside their own group block. In the adjoint norm the history transport differs from its unfolded fine path by at most
\[
 16\sum_{j=0}^{k-1}\frac{3^j-1}{2}\epsilon
 \le 4L\epsilon .
\]
The unfolded fine path in the local frame differs from identity by at most \(24L^2\delta\). Thus every full root-to-site transport differs from the identity by at most \(a=4L\epsilon+24L^2\delta\).

Let \(Q_{\rm const}\) be the exact constant \(L^{-2}\) average in this block frame, with all \(L^4\) sites and all twelve components. The full history row assigns weight \(L^{-2}\) to each fine site and uses its own complete transport. Cauchy–Schwarz on the row, and disjoint blocks, give
\(\|Q_H-Q_{\rm const}\|\le a\).
Put \(W=\operatorname{Re}(D_W(U_0,0))\). Its quadratic form is one half the sum over all covariant nearest-neighbor edge differences squared. For the ordinary internal differences in the same block frame one has
\[
 \sum_{\mathrm{internal}\;(x,y)}\|f_x-f_y\|^2
 \le 4\langle f,W f\rangle+8(6L\delta)^2\|f\|^2 .
\]
Indeed the edge triangle bound squares using \(2\|u\|^2+2\|v\|^2\), and each vertex is an incoming endpoint for at most four bonds. The internal ordinary edge Laplacian on a free side-\(L\) block has first nonzero eigenvalue \(2(1-\cos(\pi/L))\ge4/L^2\), by the one-dimensional Neumann cosine spectrum and tensor product. If \(P=Q_{\rm const}^\dagger Q_{\rm const}\) is the block constant projection, then
\[
 \|(I-P)f\|
 \le L\langle f,W f\rangle^{1/2}
       +6\sqrt2 L^2\delta\|f\|.
\]
Add this bound to \(\|P f\|=\|Q_{\rm const}f\|\le\|Q_Hf\|+a\|f\|\). The coefficient \(a+6\sqrt2 L^2\delta\) is at most \(4L\epsilon+33L^2\delta\). Under the stated condition one may absorb it and square to obtain
\[
  \|f\|^2\le 8\big(\|Q_Hf\|^2+L^2\langle f,W f\rangle\big).
\]
Since \(2/(L-1)\ge L^{-2}\), this proves (1). The bound does not restrict any spin, color or source coordinate. It establishes positivity of the oriented collapsed Pfaffian for real \(m\) in the stated interval by increasing the mass to large positive values on the same history.

## Exact singular flat histories

Use a common diagonal \(SU(2)\) subgroup with generator \(\sigma_3\). At every level let the only nonidentity temporal links be the wrap links with value \(\exp(i\pi\sigma_3/2)\). Their adjoint is minus identity on the two-dimensional color plane perpendicular to the axis. Combined with the fermionic sign this cancels the thermal seam on constant fine vectors in that plane. Preserve these time links exactly under each straight refinement.

Set all spatial links except those in direction one to identity. On every level-\(j\) edge in direction one use \(\exp(i\theta_j\sigma_3/2)\) with
\[
 \theta_j=\frac{2\pi(3^j-1)}{L-3},
 \qquad 0\le j\le k-1.
\]
All oriented face products are then identity, including across seams. If one keeps a terminal field \(U_k\), take it equal to the straight products of \(U_{k-1}\). Between successive earlier levels the difference of the two spatial adjoint rotation angles is \(\theta_{j+1}-3\theta_j=4\pi/(L-3)\). Hence the fundamental norm of the relative matrix minus identity is exactly the displayed \(\epsilon\).

On the fine field \(\theta_0=0\) and all four signed covariant shifts are identity on the constant perpendicular-color spinor subspace. This gives \(D_W(U_0,0)f=0\). Every intermediate forest sends a constant vector on that plane to another constant vector, because each offset with first coordinate \(0,1,2\) occurs equally often and other intrablock links are identity. On a charged color eigenline the stage-\(j\) scalar in this transport average is
\[
 \frac13(1+e^{\pm i\theta_j}+e^{\pm2i\theta_j}),
\]
in addition to the constant-spinor normalization factor nine. At \(j=k-1\) the angle is \(2\pi/3\), so both scalars vanish. Consequently \(Q_Hf=0\) and \(A_H(m)f=mf\) on all eight complex color-spin components of the subspace. This example has legitimate positive gauge-kernel density at every link value, and continuity also rules out any uniform inverse bound over neighborhoods of the singular history. It supplies no probability estimate for contributing histories and no estimate for the full output norm at the next scale.

## Finite replay

Run the standard-library check.

~~~sh
python3 -I -B verify_grouped_pin.py
~~~

It checks the exact rational angle recurrence, both charged color cancellations in the cyclotomic ring and the norm tolerance on several depths.

[grouped]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage45_20261124/curved_grouped_fermion_mean.md
[bare]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage30_20261124/wilson/fine/gap_and_locality.md
