# Discrete radial jet lemma for the mixed projected ordinary zero-read estimate

Mathematical source lemma for the strong mixed ordinary finite-roster contraction. It verifies the potentially delicate claim that the polynomial Taylor tests of ordinary lattice curvature ends can be taken in the actual radial-potential source test space, rather than independent continuum curvature components. Use literal forward lattice differences and the original transverse gauge end (which is an exact fine curl), original projected spin band end, lifted AP coordinates, and the actual Fields(3) polynomial radial-source tests. It does not estimate the real interacting kernels; their uniform weighted finite-difference bounds remain the original source premise.

## 1. Exact polynomial discrete Poincare lemma

For lattice coordinates u in Z^d on a lift, use Newton polynomials
\[
       b_\alpha(u)=\prod_i\binom{u_i}{\alpha_i},\qquad
       \Delta_i b_\alpha=b_{\alpha-e_i}
\]
with negative-index terms zero. This identity holds also at negative integer u and as a polynomial. The linear map \(\mathscr B:b_\alpha\mapsto x^\alpha/\alpha!\) intertwines every forward discrete difference \(\Delta_i\) with \(\partial_i\). Hence the polynomial discrete exterior derivative
\[
      d_\Delta=\sum_i e^i\wedge\Delta_i
\]
is conjugate to the ordinary polynomial de Rham differential. For any d_\Delta-closed polynomial k-form, k>0, its image under \(\mathscr B\) is a closed polynomial form and a primitive is given by the ordinary radial homotopy:
\[
 H\omega(x)=\int_0^1 t^{k-1}\iota_x\omega(tx)\,dt,\qquad
 dH+Hd=\operatorname{id}
\]
on positive-degree forms (the pullback to a point is zero). Thus the discrete closed form admits a polynomial primitive of degree at most one higher, without imposing continuum Bianchi on the raw discrete coefficients. The forward lattice form basis records the same orientation as the original plaquette difference.

Let F be an exact discrete closed lattice 2-form (in particular an exact curvature end). Its Newton Taylor polynomial through degree m about root o is
\[
       J_mF(u)=\sum_{|\alpha|\le m}(\Delta^\alpha F)(o)b_\alpha(u).
\]
Because d_\DeltaF=0 identically, \(d_\Delta J_mF=J_{m-1}(d_\Delta F)=0\) exactly: coefficientwise the differentiation of b_\alpha lowers its degree and no omitted degree>m term can affect a degree<m output. No approximate continuum closedness is assumed. For m=0 the constant 2-form is closed automatically. The polynomial primitive from the preceding paragraph gives a lattice 1-form \(A_\Delta\) with \(d_\Delta A_\Delta=J_mF\).

## 2. Actual source read uses unit-link integrals of polynomial radial potentials

For any polynomial continuum potential A_i, the unit-edge integral in direction i from u is
\[
       \mathscr I_i A_i(u)=\int_0^1 A_i(u+t e_i)\,dt.
\]
As a linear map of the finite polynomial degree≤m+1 space, \(\mathscr I_i=(e^{\partial_i}-1)/\partial_i\) is triangular with unit diagonal, invertible by a finite nilpotent series. Hence \(A_\Delta\) is exactly the edge integral of some polynomial A_i. The discrete curl of these edge integrals equals the plaquette integral of its ordinary dA. Make A radial at the root by subtracting \(d\varphi\), with the standard polynomial radial gauge scalar \(\varphi(x)=\int_0^1 x^i A_i(tx)dt\). Its edge integral is the exact lattice coboundary \(\Delta_i\varphi\), so the discrete curvature is unchanged. The resulting polynomial radial potential decomposes into the true homogeneous curvature jets of Fields(1),(3) through degree m.

This proves that the finite Newton curvature jet is in the actual polynomial source-test span: use radial potential link integrals and the original linearized plaquette/clover read. If the field uses a centered clover average rather than one forward plaquette, apply that same fixed linear average to this discrete curl; its stencil shifts commute with lattice differences, and all profile/coordinate Taylor placements follow the literal Fields recipe. Do not try to invert a clover average at a nonzero lattice momentum; only the finite local polynomial test is used. A derivative of curvature is obtained by the same centered finite differences, and the test degrees are the actual source weights. This argument establishes the source-test representation, not an exact identity between a continuum polynomial curvature and its lattice clover at all coarse momenta.

## 3. Projected spin end and remainder

The ordinary spin end S has its fine arguments in the original band, \(\Pi S=S\), with all AP seam signs on the same lift. A finite Newton polynomial J_mS need not already lie in that band. Apply the prescribed projected polynomial test \(\Pi J_mS\), which is precisely the polynomial form of Fields(3). Because the band kernel has uniform exponential moments and \(\Pi S=S\), in the local weighted norm
\[
          S-\Pi J_mS=\Pi(S-J_mS).
\]
Under the original finite-difference end bounds and one smaller fixed exponential strip, the convolution of the Newton remainder costs the full next-order fine difference factor. Indeed repeated finite-difference telescoping bounds the remainder at displacement u by \(C(1+|u|)^{m+1}\) times the supremum of differences of order m+1 over the intervening lifts. The projected kernel sums this polynomial and the spare exponential. No zero-mode spin test on the finite AP torus is invoked; these are cover polynomial jets, with the original winding/tail treatment.

For the exact curvature end, ordinary Newton Taylor remainder obeys the analogous discrete difference bound, now with the closed polynomial curvature test of §1–2. If one uses clover/centered derivatives, apply the same finite shifts to the polynomial and remainder. With physical profiles include all total monomial placements; mixed products are expanded to the required TOTAL degree, not a separate truncation in each independent root. Every surviving polynomial test up to the assigned \(\bar w\) is a product of allowed curvature radial jets, projected spin jets and total profile monomials. Their complete contracted color/spin evaluation is exactly the true uncut source read. The true short-cut tails and common-read correction are separate explicit finite-matrix arguments in the companion notes. Hence when the complete assigned read through \(\bar w\) is zero, these polynomial tests cancel; the remaining strong norm estimate uses differences of total additional order \(\bar w-\sum d_i+1\) with the already established weighted row sums and support reserve.

The exact polynomial lemma here removes the concern that a naive continuum Taylor series of lattice curvature endpoints might fail the allowed radial-source condition. It is independent of the interacting measure. It is conditional only on literal original curl/projected end identities and the weighted finite-difference bounds in the ordinary comparison, not on any new physical field or free zero mode. No physical coefficient/score.

Independent exact SymPy replay (author) on deterministic random polynomial potentials d=2,3,4, Newton m=0..3: 452 checks PASS, including discrete Bianchi, ordinary closedness, both primitives, inverse unit-edge integral and radial gauge. Exact checker/output sibling notes `twist-comparison-discrete-radial-jet-exact-check.py` and `.out`. Root narrow algebraic ACCEPT Dec29 14:55 UTC: Newton B conjugation and radial gauge exact. No inference of physical coefficient; original end kernel / finite weighted norm premises remain.
