# Ordered collisions of the normalized free Wilson odd blade

Use the frozen identity Wilson–Majorana transfer with actual antiperiodic time and trivial gauge seam as in AP_NATIVE_FIXED_FLAT_ODD_BAND. Set the physical circumference to one, \(a=1/N\), bare mass \(m=0\). This is the **free fixed history** (ordinary AP Fock heat trace, no Gauss projection), not an interacting or gauge-integrated claim. Use the local three-color odd blade \(U=i p_1p_2p_3\), its genuine balanced companion \(W=2B/a\), and the separated free normalization \(W_{\rm ren}=N^{9/2}W\). Multiplication by a fixed nonzero constant would not alter any threshold below.

Let \(E_N(k)\) be the exact free Wilson dimensionless one-particle energy,
\[
 E_N(k)=\operatorname{arcosh}\left(1+
 \frac{M_k^2+\sum_i\sin^2 k_i}{2(1+M_k)}\right),\quad
 M_k=\sum_i(1-\cos k_i),\quad k\in (2\pi/N)(\mathbb Z/N)^3.
\]
As in the separated free computation, each one-color local canonical Clifford row creates from the free Fock vacuum a one-particle vector with uniform energy-shell weight \(N^{-3}\) per mesh momentum. The canonical rotation preserves total creation weight within each combined momentum pair because their energies coincide. Distinct colors factor. Any canonical choice in the massless zero-energy block gives the same total weight at its energy, and the antiperiodic time mesh is still nontrivial. For the three independent momenta \(\mathbf k=(k_1,k_2,k_3)\), write \(w(\mathbf k)=\sum_{i=1}^3 E_N(k_i)\) and \(e=w/a\). The normalized source cancels the three factors \(N^{-3}\). The vacuum-to-intermediate balanced partner squared multiplier is \((4/a^2)\sinh^2(w/2)\), from the exact conjugation \(D=F^{-1}UF\); no small-\(w\) expansion in the high-energy region is used.

Fix a nonnegative continuous interior time test \(\chi\) of positive integral and take the same-side strictly ordered smear \(f(s,d)=\chi(s)d^k\) on the strip \(d=ra\in(0,\varepsilon)\), with \(\varepsilon\) small enough to keep both times interior. Write \(J_a=a\sum_s\chi(s)\). The complete free AP reflected vector has norm at least \(Z_N^{-1/2}\) times the magnitude of its vacuum-to-vacuum matrix entry, where the ground energy is set to zero and \(Z_N=\operatorname{Tr}e^{-H}\). That matrix entry is exactly
\[
 J_a \sum_{\mathbf k}
  a\sum_{0<ra<\varepsilon}(ra)^k
       \frac4{a^2}\sinh^2(w(\mathbf k)/2)\,e^{-r w(\mathbf k)}.
\tag{1}
\]
This is a lower bound using one endpoint sector of the full AP norm; no other thermal component is canceled or dropped from the original reflected definition. Uniform positivity of its thermal weight follows from
\[
 \log Z_N\le 6\sum_{n\in\mathbb Z^3}
       e^{-(2\pi/25)\|n\|_\infty}<\infty
\]
using the full mesh bound \(E_N(2\pi n/N)\ge (2\pi/25N)\|n\|_\infty\) in centered coordinates and the fixed two spin/no more than six total free colored polarizations per momentum. Any common scalar transfer vacuum factor cancels.

## Exact nearest-clock bound and the critical Taylor degree

At \(r=1\), the contribution to (1) from one triplet before the \(J_a\) factor is exactly \(a^{k-1}(1-e^{-w})^2\). If any spatial coordinate of one momentum has nonpositive cosine, then \(M_k\ge1\), and its energy is at least \(\log 2\) by dropping the nonnegative sine term. For \(N\ge36\), the positive-cosine mesh fraction in one coordinate is at most \(19/36\). Thus more than half the triplets have this property in **each** of their three momenta (use \([1-(19/36)^3]^3>1/2\)). Their \(w\ge\log 8\). For every \(a<\varepsilon\), the vacuum entry is therefore strictly larger than
\[
 J_a\,\frac{49}{128}\,N^{10-k}.
\]
In particular \(k=2\) gives a divergence at least of order \(N^8\) in the full reflected norm. The first two diagonal Taylor coefficients of this test vanish, so **any** scheme consisting only of counterterms against \(f(s,0)\) and \(\partial_d f(s,0)\) is identically zero on this family. This does not contradict the previous inverse-cubic *conditional* test: its required normalized bound fails already in this exact free benchmark.

For \(k=10\) there is a logarithmic lower bound at each fixed \(\varepsilon>0\). Use disjoint dyadic shells in the nine centered integer mode indices \(n\) of a triplet, \(R\le\|n\|_\infty<2R\), with \(R\) between a sufficiently large \(C/\varepsilon\) and \(cN\). There are \(\asymp R^9\) mesh points per shell. The exact dispersion lower bound above and Taylor upper bound \(E_N(2\pi n_i/N)\le C' \|n_i\|_\infty/N\) near zero imply \(e\asymp R\) there. The latter also follows directly from \(1-\cos x\le x^2/2,\ |\sin x|\le|x|\), \(1+M_k\ge1\), and \(\cosh u-1\ge u^2/2\). Choose the constants so \(w=ae\le1/2\) and \(2/e<\varepsilon\). The integers with \(1\le rw\le2\) number at least a constant times \(w^{-1}\). On them \(d\ge1/e\), the partner factor is at least \(e^2\), and \(e^{-rw}\ge e^{-2}\). Thus each triplet contributes at least a constant times \(e^{1-k}\), giving a cutoff-independent positive contribution per dyadic shell at \(k=10\). Their number diverges logarithmically.

For \(k>10\), the **vacuum entry only** does vanish in the ordered limits \(a\downarrow0\), then \(\varepsilon\downarrow0\). At all free mesh points \(0\le w\le W_*\) uniformly, from the bounded Wilson dispersion on the compact Brillouin torus. For nonzero \(w\), the unrestricted positive geometric sum \(\sum_{r\ge1}r^k e^{-rw}\) is at most \(C_{k,W_*}w^{-k-1}\), for instance by comparison with \(\int_0^\infty(1+x)^k e^{-wx}dx\) and \(w\le W_*\). Also \(4\sinh^2(w/2)\le C_{W_*}w^2\). Consequently each triplet sum is bounded by \(C_k e^{1-k}\), uniformly dominated by a summable function of its nine integer indices away from the all-zero mode (which contributes zero). For each fixed triplet its contribution tends to the usual integral \(\int_0^\varepsilon d^k e_{\infty}^2 e^{-d e_\infty}\,dd\); this tends to zero with \(\varepsilon\). Dominated convergence proves the stated criterion. It proves no upper bound on the full reflected norm, which also contains non-vacuum endpoints and general nondiagonal smear products.

The lower bound forces higher diagonal response data even before interacting corrections, for this coincident *spatially local* normalized source and time-smeared ordered product. It is not a statement about a separately spatially smeared source or grade cancellations under alternative ordering. It determines neither the required local Wilson counterterms nor an interacting anomalous exponent. Companion replay passed 9,800 exact checks and verifies nearest-clock algebra, mode counts, shell counts, and the representative geometric lower selection.
