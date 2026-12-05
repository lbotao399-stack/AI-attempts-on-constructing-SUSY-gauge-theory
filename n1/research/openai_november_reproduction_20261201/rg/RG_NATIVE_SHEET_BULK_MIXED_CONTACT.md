# Native AP mass contact on affine-sheet plus four-dimensional bulk defects

This extends the deterministic native interface estimate beyond a finite sheet union. Keep the original Wilson–Majorana AP operator, the light comparison mass \(m=\mu/N,\ |\mu|\le1\), and both original on-site mass probes, at the same spatial site and macroscopically separated clocks. Each probe is macroscopically buffered from every changed link. Every defect is a genuine bounded-diameter, arbitrary-strength link cluster in the admissible single-cluster class of the existing sheet estimate, with the same established uniform single-cluster inverse. The estimates below are uniform over all group elements in that class.

Split the representatives into sets \(A,B\). Endpoints of \(A\) lie on a fixed finite union of bounded-integer-slope affine clock sheets. These representatives have spacetime separation at least \(R\) within \(A\). Representatives of \(B\) may be anywhere in the four-torus and have spacetime separation at least \(L\) within \(B\). Require cross-family separation at least \(R\), not \(L\). For sufficiently large \(N\), take integers \(R,L\), with \(R\) a sufficiently large fixed constant and
\[
 R\le L\le N/2,\qquad L^4\ge \Lambda N,
\]
with \(\Lambda\) a sufficiently large constant. All distances are periodic maximum distances; constants absorb the bounded endpoint displacement and are uniform in sheet offsets. Let \(J=|A|+|B|\). Then the actual native inverse exists and the original signed mass contact obeys
\[
 |H_U-H_0|\le C JN^{-9},\qquad -H_U\ge \tfrac12 c_\delta N^{-6}.
\]
For \(L\asymp \Lambda^{1/4}N^{1/4}\), this permits simultaneously \(\Theta(N^3)\) four-dimensional and \(\Theta(N^3)\) sheet clusters. The bulk support need not be coverable by any fixed number of graph sheets: a cartesian bulk net in a buffered four-dimensional box gives \(\Theta(N/L)\) clocks for each of \(\Theta((N/L)^3)\) spatial sites. For simultaneous sheet packing one can put a flat sheet in a disjoint buffered clock interval. Cross-family separations and all native source buffers are then satisfied. The estimate also permits interlacing, with bulk defects only \(R\) away from individual sheet defects.

## Mixed block: near and far, without an extra logarithm

Let \(d\) denote spacetime distance. The native free inverse has \(\|G_0(a,b)\|\le C(1+d(a,b))^{-3}\), including AP seam signs. At a representative each cluster contributes only a fixed number of endpoints and spin/color dimensions. Thus scalar representative majorants bound the actual block norms; a constant prefactor suffices for the bounded endpoint shifts. Write \(k(a,b)=(1+d(a,b))^{-3}\). The argument for the opposite block uses the same transpose majorant and does not require the AP inverse to be self-adjoint.

For \(d(a,b)<L/3\), each row \(a\) can meet at most one \(b\), by \(L\)-separation. Consequently the square of the norm of this near block is bounded by the supremum over \(b\) of \(\sum_{a:d(a,b)<L/3} k(a,b)^2\). For a ball of radius \(s\) around any spacetime point, piecewise-sheet packing gives \(\# A\cap B(s)\le C(1+s/R)^3\) (the constant includes the fixed sheet count; one can assign each representative to its own endpoint sheet). The cross-family exclusion and dyadic shells from \(R\) give \(\sum_{a}k(a,b)^2\le C R^{-6}\). Thus the near norm is \(O(R^{-3})\), including bulk sites at height only \(R\).

For the far block \(M_{ab}=k(a,b)\mathbf1_{d(a,b)\ge L/3}\), surround each bulk representative by a disjoint torus ball of radius \(\lfloor L/12\rfloor\); \(L\) is large and can be restricted to \(L\le N/2\) for the asymptotic statement. Each ball has volume comparable to \(L^4\). If \(z\) lies in the ball about a bulk representative contributing to both \(M_{ab}\) and \(M_{a'b}\), both distances to \(a,a'\) are at least \(L/4\) and comparable to the original distances with uniform constants. Therefore
\[
 (MM^\top)_{aa'}\le C L^{-4}
 \sum_{\substack{z:\\ d(a,z),d(a',z)\ge L/4}}
 (1+d(a,z))^{-3}(1+d(a',z))^{-3}
 \le \frac{C}{L^4(L+d(a,a'))^2}.
\]
Here is the finite-torus convolution estimate. If \(u=d(a,a')\le L\), the region \(d(a,z)\le 2L\) has \(O(L^4)\) points and each retained summand is \(O(L^{-6})\). Outside it the distances are comparable and the dyadic sum of \(r^4r^{-6}\) is \(O(L^{-2})\). If \(u>L\), split the two disjoint balls of radius \(u/3\) about \(a,a'\) and their complement. Each ball contributes \(Cu^{-3}\sum_{r\lesssim u}(1+r)^{-3}\) over its points, which is \(O(u^{-2})\) by four-dimensional shells. On the complement the portion \(d(a,z)\le 2u\) has two distances \(\gtrsim u\); beyond that the distances are comparable. Both contributions are again \(O(u^{-2})\). This reasoning uses only cyclic triangle inequalities and the four-dimensional ball upper count, so it also covers wrap-around.

Sheet packing now gives
\[
 \sup_a \sum_{a'\in A}(L+d(a,a'))^{-2}
 \le C\left(L^{-2}+N/R^3\right).
\]
Indeed \(L\ge R\); the central ball costs \(C(L^{-2}+L/R^3)\), and dyadic shells until the torus diameter cost \(C\sum_{s} s/R^3\). As \(MM^\top\) is symmetric and nonnegative entrywise, the row sum bounds its norm. In particular the total mixed norm obeys
\[
 \|G_{0,AB}\|,\ \|G_{0,BA}\|\le C\left[R^{-3}
 +L^{-2}\sqrt{L^{-2}+N/R^3}\right].
\]
A bound obtained by multiplying two unweighted row sums would instead spend a sheet logarithm. The composition estimate avoids it without assuming mixed slope cancellation, weighted independence, or a positive-kernel replacement for the contact itself.

## Native inverse and original contact

The sheet-to-sheet off-cluster-diagonal blocks have norm at most \(C R^{-3}\) by `RG_NATIVE_PIECEWISE_TILTED_SHEETS_CONTACT.md`. Within the bulk the absolute row and column sums over off-diagonal clusters give \(C N/L^4\) by the four-dimensional packing bound \(\# B\cap B(s)\le C(1+s/L)^4\) and dyadic shells starting at \(L\). Combining the bounds gives a small norm for the complete original off-diagonal free interface: first choose \(R\) large, then \(N/L^4\le\Lambda^{-1}\) small. The AP phases and both orientations are retained in the actual interface. The positive kernel was used only for upper bounds.

Insert the established single-cluster diagonal inverses and apply the Neumann inverse to the full bounded endpoint interface of \(D_U=D_0+EVE^*\). Its norm stays uniformly bounded, and all links are retained as original adjoint transport. As in the sheet result, each true probe-to-endpoint free vector has norm \(O(\sqrt J N^{-3})\) by the macroscopic buffer, and Woodbury changes each of the two cross propagators by \(O(JN^{-6})\). Using the unchanged native Hessian \(H_U=\tfrac12\operatorname{tr}[G_U(x,y)G_U(y,x)]\) gives \(O(JN^{-9}+J^2N^{-12})\); the packing bound \(J\le C(N^3/R^3+N^4/L^4)\) absorbs the second term and lets the error be less than half the original flat \(-H_0\ge c_\delta N^{-6}\) by choosing \(R,\Lambda\) large. There is no surrogate source, changed weight, added observable, or average over exterior fields. This is not an interacting gauge probability estimate, native critical-trajectory result, or a claim about the heavy Ward sign at \(m=-1/2\).

The independent verifier replays 12,043 exact integer comparisons (55 far Gram entries, five interlaced near cross pairs and 129 individual ball seam crossings). It checks periodic near-block uniqueness, exact endpoints and ball separation, and implements the far \(MM^\top\) entry bound by a denominator-free, dyadically discretized radial majorant with exact integer arithmetic. It checks an interlaced fixture with cross-family pairs closer than \(L/3\), together with periodic seams and cross-representative distances both below and above \(L\). The analytic theorem is not inferred from the finite fixtures.
