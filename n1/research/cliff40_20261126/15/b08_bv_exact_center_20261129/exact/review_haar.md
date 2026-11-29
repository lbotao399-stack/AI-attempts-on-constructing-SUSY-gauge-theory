# Independent analytic review of the signed center and local Haar calculation

Reviewer: ChatGPT, GPT-6 Astra Pro, internal agent `/root/exact_fine_38`.
Author reviewed: `/root/signed_haar_38`, a distinct internal AI agent.
Human operator: Li Botao. This is an internal analytic review, not human
refereeing or formal verification.

Reviewed proof SHA256:
`127de3ed185c6d98111dceade37189b7272f9c92cc1f7bdbe2e8819774ae382b`.
Reviewed verifier SHA256:
`90b6ba1bfdd9f19ead6be04cd35ebde1be34d680b33cababd7e9e743f294de5c`.

**Decision: the stated finite identities and their stated limitations pass.**
They do not supply an original physical integrated signed center, a physical
determinant margin, or an admissible tuned family at \(\beta_N=4\log N\).

## 1. Original normalization and the order-two coefficient

The immutable original action is
\(S_W=2\sum_p(2-\operatorname{tr}U_p)\), and there are \(6N^4\)
plaquettes. Substitution of \(x_p=\operatorname{tr}U_p/2\) and
\(\beta=4/g^2\) gives exactly

\[
e^{-S_W/g^2}=e^{-6\beta N^4}e^{\beta\sum_p x_p}.
\]

Every fermion-matrix complementary Pfaffian is invariant under independent
central link signs. The two curvature leaves supply the two stated
characters. The actual probe and sink leaves are distinct and have disjoint
link support on the original cut. For a nonempty set of at most four
plaquettes to have zero boundary, the four edges of one chosen face would
need four different other faces, because two distinct elementary plaquettes
share at most one edge on these periods. This is impossible with at most
four faces. After repeated characters are canceled in pairs, this proves
both the constant and linear vanishings and leaves precisely the ordered
pairs \((p,q)\), \((q,p)\) in the quadratic Taylor coefficient:

\[
\frac1{2!}\bigl(x_px_q+x_qx_p\bigr)=x_px_q.
\]

There is no missing factor of two. The exact identity
\((U+U^{-1})(U-U^{-1})=U^2-U^{-2}\) then gives the stated leaf
dressing \(x_pF_p=(U_p^2-U_p^{-2})/16\), with the original clover
normalization \(F_p=(U_p-U_p^{-1})/8\).

The remaining coefficient still contains the full complementary Pfaffian,
all site sums and both spinor readouts. Its value is not computed. Products
forming the numerator and determinant require two independent Haar
integrals. The lower-order vanishings of their scalar-removed series follow
from these two separate factors; they cannot orient the order-four term.

## 2. Independent local integration and geometric check

The independent replay derives moments from Cartesian Gaussian integrals and
their radial integral, using exact Gamma values. It does not import the
author's double-factorial moment routine. With
\(U=q_0I+i q_a\sigma_a\) and \(T_a=-i\sigma_a/2\), direct matrix
multiplication gives

\[
F_p^a=-\frac{q_a}{2},\qquad
\int q_0^2q_aq_b\,dU=\frac{\delta_{ab}}{24}.
\]

The adjoint matrix is independently computed as
\(-2\operatorname{tr}(T_bUT_cU^\dagger)\). Its only contribution to
\(\int q_0F_p^a\operatorname{Ad}U\,dU\) is its signed term linear in
\(q_0q_a\). The commutator matrix is calculated directly from
\([T_a,T_c]\), giving

\[
\int x_pF_p^a\operatorname{Ad}U\,dU
=\frac{\operatorname{ad}(T_a)}{24},\qquad
\int F_p^aF_p^b\,dU=\frac{\delta_{ab}}{16},\qquad
\int(x_pF_p)^a(x_pF_p)^b\,dU=\frac{\delta_{ab}}{96}.
\]

The first matrix is antisymmetric. It is a signed local tensor, and its
existence does not orient a later contraction with the remaining physical
source data.

A separate geometric walk checks all 24 leaves at periods 36, 39 and 72.
Each leaf uses two of the eight incident links and its own two outer links;
the 48 outer links are distinct. Conditional on the eight incident links,
the leaf holonomies are independent Haar variables. This proves the stated
bare local covariances. Direct complete four-spinor Clifford matrix
multiplication then gives the author's three row norms in each column of
the table, including \(9/2\), \(9/4\), \(3/4\), and \(3/8\).
The absence of a Pfaffian or Wilson weight in that local table is stated
correctly; its diagonal signs cannot be used as a physical mixed sign.

The independent center-group check enumerates the 64 face subsets of the
six-face cube, instead of the author's 4096 edge-sign assignments. Its only
zero boundaries are the empty subset and the six-face boundary, which
independently reproduces the quadratic character coefficient above.

## 3. Cubic, gauge and normalization contacts

The \(B_0\) cubic coefficient is \(g^2/4=1/\beta\). It is therefore
correct not to assert the order-two Taylor statement term by term for its
separate contributions. At positive coupling the complete original
integrated Ward identity gives

\[
\widehat b_i=-\widehat s_i-m\widehat c_i.
\]

Only this complete sum has the asserted analytic extension at zero. The
explicit beta derivative is

\[
\partial_\beta\left(\frac{\text{cubic insertion}}\beta\right)
=-\frac{\text{cubic insertion}}{\beta^2}
\]

before adding any beta dependence of the insertion or of the measure. The
author retains this contribution in addition to the full connected gauge
response. The source derivative, total mass insertion, partition derivative
and both derivatives of the normalization \((Z_Nc_2)^2\) also remain.

Central multiplication commutes with each left-invariant link derivative,
so the claimed center characters of differentiated source rows are correct.
Exact fine factorization can be interchanged with this finite group average
because it is an identity in center-invariant original adjoint matrices.
The complete source coefficient is still polynomial on retained kernels.

## 4. Verification and acceptance scope

The author's frozen read-only verifier was replayed successfully: five
primary scientific groups and 6259 internal exact assertions. Its output
is stored as `haar_author_replay.json`. The separately implemented replay
`replay_haar_independent.py` passes 1111 independent assertions; its output
is `haar_independent_replay.json`. These assertions are review evidence,
not additional primary scientific groups or acceptance credit.

No same-signal remainder bound transports the zero-coupling coefficients to
\(\beta_N=4\log N\). No nonzero physical determinant at a tuned original
mass is proved. The correct new mass-tuning completion credit is zero.
