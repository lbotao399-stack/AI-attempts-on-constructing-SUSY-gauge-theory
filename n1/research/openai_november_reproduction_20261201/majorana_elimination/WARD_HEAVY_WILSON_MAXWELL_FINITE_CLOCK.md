# Heavy Wilson–Maxwell benchmark at the original clock

Take \(m=-1/2,\ t=N/3,\ 3\mid N\) in the [full Wilson–Maxwell comparison](finite_thermal_negative_ward.md): free adjoint Wilson fermion with the original time AP seam, periodic free Maxwell curvature with its constant four-momentum omitted, all clover planes and the original zero total spatial momentum source. This uses the exact paired finite-lattice comparison, not an approximation to the interacting Haar integral. In particular the Maxwell reference has no interacting Majorana Pfaffian weight.

Write the two full squared norms as \(p_\pm\), and \(Q_\pm\) for their electric–full pairings. Use \(P,\widehat\delta\) in their vacuum-normalized comparator units, with the same physical centered stencil in all rows. Put \(L=\sinh(\log2)=3/4\), \(C_h=\cosh(\log2)=5/4\). For \(\kappa=2\pi|n|\), \(n\in\mathbb Z^3\setminus0\), define
\[
 h_+(\kappa)=\frac{e^{-\kappa/3}}{1-e^{-\kappa}},\qquad h_-(\kappa)=\frac{e^{-2\kappa/3}}{1-e^{-\kappa}},\qquad
 T=\sum_n\kappa(h_++h_-),\quad U=\sum_n\kappa^2(h_+-h_-).
\]
Both series converge and \(T,U>0\). In these conventions,
\[
\begin{split}
 \frac{P}{2p_+p_-}&=-\frac9{16}\left[1+\frac U N\left(\frac1T+\frac1{T+3}\right)\right]+O(N^{-2}),\\
 \frac{\widehat\delta}{2p_+p_-}&=\frac34+\frac U N\left(\frac1{2T}+\frac{3}{4(T+3)}\right)+O(N^{-2}),\\
 \frac P{\widehat\delta}&=-\frac34-\frac{U}{4TN}+O(N^{-2}).
\end{split}
\]
Thus this comparator has the two desired signs eventually at the fixed heavy mass, and its mass ratio approaches \(-3/4\) from below. The \(3\) in the electric channel is the exact zero-spatial photon term, not a normalization freedom.

## Derivation

At \(m=-1/2\) set \(y_i=1-\cos k_i\), \(w=\sum y_i\), \(A=1/2+w\), \(M=\log2\). The heavy identity \(2A(\cosh E_{\rm f}-\cosh M)=w/2+2\sum_{i<j}y_i y_j\) puts the unique fermion minimum at zero and bounds the reverse fermion arc by an exponentially small relative contribution at \(t,t\pm1\). The forward pole spin selects electric in \(+\), magnetic in \(-\); the opposite diagonal is \(O(|k|^2)\) relative to the like-type coefficient. For \(k=2\pi n/N\) let \(\omega\) be the periodic photon energy. In the exact like-type and mixed sums of the [replay](check_finite_thermal_negative_ward.py), the like-type plane numerators are \(2|k|^2+O(|k|^4)\) before the leading selected-spin factor \(2\). The signed mixed entry is \(\pm\mathrm{mag}\,\sinh\omega/\sinh E_{\rm f}\), opposite on the two photon arcs, with its forward-fermion sign as in that replay. Now \(E_{\rm f}=M+O(|k|^2)\) and \(\omega=|k|+O(|k|^3)\). The common leading factor \(1/(2A)\) tends to one. In that common divided-clover normalization, omit the shared spatial volume factor and divide all weights by \(2e^{-Mt}/N\). The leading selected nonzero-mode coefficient is \(\kappa h_\pm\), and the relative mixed part summed over the two arcs is \(U/(2LN)\) in either spin. The electric zero-spatial mode contributes exactly \(3+O(e^{-cN})\) in these units at the central time, with its centered derivative \(-L\) times that weight up to exponentially small reverse-fermion terms. There is no magnetic or mixed zero mode.

On a forward fermion and either photon arc the time slope multiplier is
\[
 -\sinh(E_{\rm f}\pm\omega)=-L\mp C_h\kappa/N+O(|k|^2).
\]
Write \(T_+=T+3,\ T_-=T\) and \(\dot p=(p(t+1)-p(t-1))/2\). Subtract the common constant multiplier before taking ratios: corrections to the weights multiply a slope difference already of order \(1/N\), so they only change the remainder. It follows that
\[
 \dot p_\sigma/p_\sigma=-L-C_h U/(NT_\sigma)+O(N^{-2}),\quad
 \dot Q_+/p_+=-L+(1/2-C_h)U/(NT_+)+O(N^{-2}),\quad
 \dot Q_-/p_-=-U/(2NT_-)+O(N^{-2}).
\]
Here \(p_+-Q_+\) contains the one mixed term and the suppressed wrong diagonal; \(Q_-\) contains the same one mixed term and its suppressed wrong diagonal. This fixes the mixed signs without using only the diagonal spin purity. Substitute into \(P=2(\dot p_+\dot Q_--\dot p_-\dot Q_+)\) and \(\widehat\delta=-2(p_+\dot Q_-+p_-\dot Q_+)\).

For the uniform summed error, split at \(|n|_\infty\le N^{1/8}\). On that set elementary pole Taylor estimates give a remainder bounded by \(C(1+|n|^r)e^{-c|n|}/N^2\) for some fixed \(r\): \(N\omega-\kappa=O(\kappa^3/N^2)\), \(t(E_{\rm f}-M)=O(\kappa^2/N)\), the periodic denominator stays separated from zero for nonzero modes, and same-plane trigonometric errors after the leading photon factor are \(O(|k|^2)\) relative. The centered quotients use the subtracted slopes above, so no expansion of the leading \(O(\kappa^2/N)\) fermion weight coefficient is needed. Outside the split, \(\omega\ge c|k|\) and \(E_{\rm f}\ge M\) imply an exponentially summable momentum majorant also for both neighboring times. That part is smaller than every inverse power of \(N\). The nonzero limiting magnetic sum and exact electric zero mode justify all divisions.

## Directed replay and scope

The [heavy replay](replay_heavy_free_maxwell.py) calls the existing full finite-torus mode sum with the exact rational mass \(-1/2\). It does not substitute the asymptotic expansion for the finite data. The lattice series replay gives \(T\in[24.3979252502,24.3979252503]\) and \(U\in[285.5814451640,285.5814451642]\). In particular \(U/(4T)\in[2.9262882215,2.9262882216]\). It verifies both strict signs at every admitted cutoff from 36 to 99, and at 108 and 120. Representative outward intervals, here rounded further, are:

| \(N\) | \(P/(2p_+p_-)\) | \(\widehat\delta/(2p_+p_-)\) | \(P/\widehat\delta\) |
|---:|---:|---:|---:|
| 36 | \([-0.945735,-0.945734]\) | \([1.191492,1.191493]\) | \([-0.793739,-0.793738]\) |
| 48 | \([-0.842832,-0.842831]\) | \([1.067213,1.067214]\) | \([-0.789750,-0.789749]\) |
| 72 | \([-0.744589,-0.744588]\) | \([0.953404,0.953405]\) | \([-0.780980,-0.780979]\) |
| 96 | \([-0.697317,-0.697316]\) | \([0.899836,0.899837]\) | \([-0.774938,-0.774937]\) |
| 120 | \([-0.669530,-0.669529]\) | \([0.868630,0.868631]\) | \([-0.770787,-0.770786]\) |

The interval tail groups by \(|n|_\infty=l\), uses at most \(26l^2\) modes, \(6l<\kappa<11l\), and a geometric bound starting at \(l=23\).

A relative original-law comparison must control the eight interacting selfcorrelations or the physical mixed slope in native units. Frozen-field signs and the comparators here do not establish that comparison or the unrestricted B08.3.3 sign; the accepted score does not change.
