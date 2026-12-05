# Original Wilson strict-subpole odd screening without a separation-independent rare-event floor

This is a quantitative refinement of the existing strict-subpole proof, not a proof of the critical mass. Use the same original Wilson–Majorana action, one AP time direction, \(E=\sum_p(1-\operatorname{tr}U_p/2)\), \(\beta=4\log N/K\), and the same compatible cofinal mesobox tilings of even \(N/L\) with \(\sqrt\beta\le L\le2\sqrt\beta\) as [pinned PR #53, signed chessboard](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_subpole_signed_chessboard.md). Fix \(b<b_{\rm pole}\), and take \(m\in[-b/\beta,0]\). Retain original odd words and exceptional scale; no positive sign or nonzero propagating witness is claimed.

**Proposition.** At two source supports at cyclic graph distance \(d\ge C_b\beta^3\log(2+\beta)\), a genuine original pair of odd words, of total degree \(2r\) fixed, has true normalized absolute raw expectation bounded by
\[
 C_b L_Q(N,\beta)\,\beta^{5r}\,
      \exp\{-c_{b,K}\,d/[\beta\log(2+\beta)]\} .
\]
Here \(L_Q\) is the actual sum of absolute expansion coefficients in site-spin-color rows, and bounded scalar gauge spectators are allowed as multiplicative coefficient envelopes. Fixed finitely many original local even derivative insertion vertices inside the full expansion obey the same estimate after the corresponding polynomial costs. This refines the older additive \(e^{-c d/\beta}+e^{-c\beta^2}\) bound at physical distances: the new error is exponentially small in the separation divided by \(\beta\log\beta\), rather than only in \(\beta^2\). It does not prove the sharper pure \(e^{-cd/\beta}\) rate for the full strict coefficient window or extend that window to the actual critical mass.

## Imported exact positive lift and its marked-count tail

For a gauge field let \(k(U)\) be the number of marked \(\sqrt\beta\)-mesoboxes in PR #53. Its original thermal proof constructs a diagonal nonnegative true local shift \(H\), supported on the marked boxes, with per-site magnitude \(h\le C_b/\beta\), a positive lifted Pfaffian \(\operatorname{Pf}(C[D_m+H])\), and the positive scalar factor \(J(U)=\det(I+\lambda A)^{1/2}\ge1\) where \(A\) is the site shift in the conjugated contact formula. Set \(\mathcal L=J\operatorname{Pf}(C[D_m+H])\). The same theorem supplies all-field \(\|(D_m+H)^{-1}\|\le C_b\beta\), bounded original complementary comass \(F_r\le(C_b\beta)^r\mathcal L\), and
\(\int \mathcal L e^{-\beta E}/Z_{\rm AP}\le1+Ce^{-c\beta^2}\).
These are the actual full shifted operators/weights; the new proof neither removes the exceptional boxes nor changes the physical source.

We need the tail for *many* marked boxes rather than merely at least one. For any prescribed set \(S\) of \(j\) distinct mesoboxes, multiply the exact product \(\prod_B(1+Y_1(B)-Y_0(B))\) by their actual true indicator product. On each specified box its factor reduces **exactly to \(Y_1(B)\)**, because \(Y_0^2=Y_0\) and \(Y_0Y_1=Y_1\) before any gauge or Grassmann integration. Thus by the original all-AP chessboard (4), the true positive lifted integral enforcing all those marks, measured in original all-AP partition units, is \(\le q^j(1+2q)^{M-j}\), \(q=e^{-c_0L^4}\), \(M=N^4/L^4\). The original pointwise gapped closed-path seam comparison transfers it to physical AP, multiplying by \(1+o(1)\) on the same field, and the original partition seam ratio is \(1+O(e^{-c\beta^2})\). Combining positivity with the subset union bound, \(\binom Mj\le M^j\), gives
\[
 \frac{1}{Z_{\rm AP}}\int_{k(U)\ge j} \mathcal L(U)e^{-\beta E}\,dU
 \le C \exp(-c_1 j L^4).
\]
Indeed \(\log M=O_K(\beta)\ll L^4\), and \((1+2q)^M\) is bounded. This uses the exact common marked configurations and same-history signed integration before lifting; no fixed-degree polynomial assumption on the whole lift or box mark is needed.

## Separated expansion around the true lifted law

At any fine field, express the original raw word by the literal Grassmann identity which expands away the positive local mass \(H\) around \(D_m+H\). The shift is diagonal in site/color and uses the fixed local skew spin charge. In a fixed local charge basis at each site its normalized mass exponential is exactly a product of at most six factors \(1\pm h\lambda_a\lambda_b\), with disjoint coordinate pairs, no arbitrary covariance at the original Pfaffian zeros. The support of these auxiliary *terms in an exact expansion* (no new physical field) lies in the original \(k(U)\) marked boxes. The lifted Pfaffian overall factor is \(\le\mathcal L\); all remaining Gaussian source covariances are the complete \(G=(C[D_m+H])^{-1}\) at that field.

Since \(D_m+H\) has its true local shift, conjugation by the exponential of a 1-Lipschitz periodic lattice distance changes only the eight original adjoint hopping terms, with bounded operator norm perturbation \(C(e^\rho-1)\). For \(\rho=c/\beta\) the true uniform lifted inverse and its conjugates give \(|G_{xy}|\le C_b\beta e^{-\rho d(x,y)}\). The seam phases remain in every hopping term. In dimension four, the nonnegative matrix of absolute entries weighted by \(e^{(\rho/2)d(x,y)}\) therefore has a uniform row-sum bound \(C_b\beta^5\), including spin/color multiplicities. The estimate follows by counting lattice sites in graph spheres (\(\lesssim j^3\) at radius \(j\); a periodic sphere never has more than the corresponding lifts) and summing the exact thermal-geometric tail. 

For a fixed subset of \(a\) local mass pairs, every complete matching of the original \(2r\) source coordinates plus the \(2a\) inserted coordinates contains a path between \(A,B\) after the two endpoint words are each grouped and local extra mass pairs are separate vertices. Internal pairings remove two degrees; only the two endpoint groups have odd degree. Thus in every matching the **sum of the physical match lengths** is at least \(d\). Weight all match factors by \(e^{(\rho/2)d(x,y)}\) and extract \(e^{-(\rho/2)d}\). The total unsigned sum of weighted products over a set of distinct coordinates is at most \((C_b\beta^5)^{r+a}\): induct on its cardinality, pair the first row to all other rows using their true full row-sum upper bound, then apply induction. Repeated coordinates are an identically zero Grassmann word; expanding a fixed bounded-smeared endpoint into original coordinates costs at most its absolute envelope (polynomial cutoff cost for a fixed number of normalized row vectors). The resulting fieldwise upper bound, now exact through all original zeros because it is an expansion with a nonsingular lift, is
\[
 |Q(U)|\le L_Q(C_b\beta^5)^r e^{-c_2 d/\beta}\,
            (1+C_b\beta^4)^{6L^4 k(U)}\,\mathcal L(U).
\]
Each inserted pair has its true factor \(h=O(1/\beta)\); no inserted pair was dropped, including odd transfer paths that enter and leave successive marked regions. 

## Balance the number of bad boxes

Choose
\[
 k_0=\left\lfloor\frac{c_2 d}{C_2\beta L^4\log(2+\beta)}\right\rfloor
\]
with a sufficiently large fixed \(C_2\), and assume \(d\ge C_b\beta^3\log(2+\beta)\) so \(k_0\ge1\) and the floor retains a fixed fraction. For \(k(U)<k_0\), use the pointwise separated lift expansion: its mass-expansion factor costs at most \(e^{c_2d/(2\beta)}\), leaving a true \(e^{-c_2 d/(2\beta)}\) factor at original normalized scale. For \(k(U)\ge k_0\) forget the local separated expansion and instead use the original exact complementary comass \(F_r\le(C_b\beta)^r\mathcal L\). The lifted many-box tail gives \(e^{-c_1 L^4 k_0}\le e^{-c_3 d/(\beta\log(2+\beta))}\). Summing yields the asserted normalized decay. A fixed number of additional even local non-mass vertices of polynomial envelope can be pulled into the Grassmann expansion: their grouped degrees are even, a connecting path still exists, and any finite bounded-range spread changes the distance lower by \(O(1)\). For arbitrary odd nonlocal source definitions the actual support/parity hypothesis must be checked.

This genuine broad strict-subpole estimate complements the recent no-tiling small-\(\kappa\) Wilson AP rare-event-absorption theorem, which has stronger \(e^{-c d/\beta}\) rate but a smaller bare coefficient window and polynomial marked-source architecture. Neither method gives a positive X3 witness or identifies the actual tuned mass, and the current score remains unchanged.


## Stronger refinement: complex interpolation removes the \(\log\beta\) loss

The conclusion can be sharpened to \(C L_Q\beta^r e^{-c d/\beta}\) for \(d\ge C_b\beta^3\), by avoiding the many-insertion expansion. Freeze an original fine configuration and the associated actual supported lift \(H\). Introduce only an auxiliary complex parameter \(z\) in the finite skew matrix
\[
 D_z=D_m+H-zH,\qquad Q_z=\int O_A O_B\, e^{-\lambda^T C D_z\lambda/2}\,d\lambda .
\]
All explicit gauge and bare-\(m\) source coefficients are held at their original values (any bounded measurable spectator is held fixed too), and \(Q_1=Q\) exactly. This is a polynomial of degree at most \(6 L^4 k(U)\), since the linear skew perturbation occupies only \(12L^4 k\) Grassmann coordinates; the source insertion cannot increase the degree. There is no division by the original \(z=1\) Pfaffian.

For a fixed disk \(|z|\le s_0<1\) independent of the lattice, \(\|(D_m+H)^{-1}zH\|\le1/2\) by the original all-field lifted inverse \(O(\beta)\) and \(\|H\|=O(1/\beta)\). Hence \(\|D_z^{-1}\|\le C_b\beta\) throughout that disk. A Combes–Thomas conjugation there has the same original offsite hopping terms (all changes are diagonal in site), so each cross-slab pairing is bounded by \(C_b\beta e^{-c d/\beta}\). The complex skew matrix stays nonsingular on the disk; since a fixed odd–odd Wick matching crosses between the two slabs, it gives a full marked normalized estimate. The same holds for a fixed number of local even inserted responses by the path version of the same argument.

Finally the actual ratio of Pfaffian moduli satisfies
\[
 \frac{|\operatorname{Pf}(C D_z)|}{\operatorname{Pf}(C[D_m+H])}
  =|\det(I-z(D_m+H)^{-1}H)|^{1/2}
  \le (1+C_b s_0)^{6L^4 k(U)} .
\]
The rank bound gives at most \(12L^4 k\) possibly nonzero eigenvalues of the perturbation, and these lie inside its norm disk even if it is nonnormal. This is a bound on the complex lift, not a proposed change of the real measure. Consequently
\[
 \sup_{|z|\le s_0}|Q_z|
  \le C_bL_Q\beta^r e^{-c_2 d/\beta+C_b k L^4}\mathcal L .
\]
Cauchy's coefficient formula for the degree-\(D\) polynomial \(Q_z\) bounds its value at one by its disk supremum times \(\sum_{j=0}^D s_0^{-j}\le C_{s_0}e^{C_{s_0}D}\). This gives the same fieldwise separated estimate at the true original \(z=1\), including its possible zero sector, with the right side still \(e^{-c_2 d/\beta+C_3 k L^4}\), not \(e^{-c_2 d/\beta+C_3 k L^4\log\beta}\).

Split now at \(k_0=\lfloor c_2 d/(2C_3\beta L^4)\rfloor\), with \(d\ge C_b\beta^3\) so the floor is nonempty and retains a fixed fraction; if \(k_0>M\) the many-box event is empty. Few marks retain \(e^{-c_2d/(2\beta)}\) against the bounded actual lifted normalization; many marks use the unchanged exact complementary comass and the lifted count tail \(e^{-c_1L^4k_0}\le e^{-c_4d/\beta}\). This proves the stronger \(C L_Q\beta^r e^{-c d/\beta}\) bound, without insertion-specific small-ball or extra local gauge-degree assumptions, on the original compatible strict-\(b\) tilings. The preceding direct unlift expansion remains a separately checkable backup with a weaker logarithmic rate. Both are screening statements, not a tuned-mass or positive-source result.


**No lower separation restriction in the final estimate.** When \(d<C_4\beta^3\), use the split \(k=0\) versus \(k\ge1\). The zero-mark field has the direct separated estimate with no extrapolation cost. The many-mark integral with \(j=1\) gives \(e^{-c L^4}\le e^{-c'd/\beta}\) after choosing \(c'\le c/C_4\) since \(L^4\ge\beta^2\). Thus the final sharper exponential holds for all permitted separated clocks, with suitably adjusted constants, while the macroscopic \(d\asymp N\) use is the intended one. The separate independent audit checks the exact AP orientation and complex interpolation without any original background sign assumption.


## Uniform full-degree separated source norm

The complex proof also gives a degree-uniform statement for the complete separated odd **comass**, not just fixed \(r\). For a fixed fine field and two disjoint source slabs \(A,B\) at distance \(d\), let \(F_r^{A,B}\) be the supremum of absolute raw original \(2r\)-row exterior coefficients with an odd number of orthonormal rows supported in each of \(A,B\). Row families may depend on the fine gauge field; the bound below is pointwise before taking the supremum. Arbitrary rows factor their actual exterior Gram volume using Gram–Schmidt separately in the two slabs; zero volume gives the zero word. Distinct slab supports make all retained orthonormal rows mutually orthogonal. These are the exact physical AP Grassmann rows, not separately gauge-averaged approximations. Then in the same strict domains
\[
 \frac{1}{Z_{\rm AP}}\int e^{-\beta E}\,
        \max_{1\le r\le6V}(c_5/\beta)^r F_r^{A,B}(U)\,dU
 \le C e^{-c_6 d/\beta}.
\]

Indeed, on the same complex lifted disk compress the complete skew covariance to those \(2r\) orthonormal rows, with diagonal blocks \(G_A,G_B\) and offdiagonal \(X\). Its operator norm is at most \(C\beta\). Orthogonal support and the exact cyclic CT estimate give \(\|X\|\le C\beta e^{-c d/\beta}\). For \(0\le s\le1\) put \(G_s=(1-s)\operatorname{diag}(G_A,G_B)+sG\). Both block pinching and compression are norm contractions, so \(\|G_s\|\le C\beta\); no invertibility of \(G_s\) is needed. The two blocks have odd dimension, hence \(\mathrm{Pf}(G_0)=0\). Differentiate the skew Pfaffian polynomial in \(s\): only cross entries contribute, each paired with a true complementary Pfaffian of size \(2r-2\), whose modulus is \(\le(C\beta)^{r-1}\) by its determinant bound. There are at most \(r^2\) cross entries (the product of the two odd dimensions is at most \(r^2\)); each has modulus at most \(\|X\|\). Integration in \(s\) gives
\[
 |\mathrm{Pf}(G)|\le r^2(C\beta)^r e^{-c d/\beta}.
\]
This avoids factorial pairing constants. The high degree resides only in the physical endpoint rows, not in the polynomial degree of the complex unlift parameter, still \(\le6 k L^4\). The true rank determinant and Cauchy extrapolation therefore give the pointwise bound with a common \(e^{-c d/\beta+C kL^4}\mathcal L\) on low mark counts, after multiplying by \((c_5/\beta)^r\) and choosing \(c_5\) small so \(r^2(c_5 C)^r\le1\) for all \(r\). On many marks use the already degree-uniform exact bound (3) of #53 for the original full complementary comass. Taking the supremum and the maximum fieldwise then the same mark-count split proves the display with the **original** AP partition. This degree-uniform assertion is for the two source slabs themselves; an arbitrary growing number of additional distributed derivative vertices is not included.
