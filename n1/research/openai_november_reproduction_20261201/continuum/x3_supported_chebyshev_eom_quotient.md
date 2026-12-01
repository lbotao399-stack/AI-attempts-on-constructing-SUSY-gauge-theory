# Exact native Chebyshev filtering in the positive-time EOM quotient

Use the original Wilson–Majorana finite torus, AP physical trace and
canonical reflection of [#268](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/67167043b2f05b73e0702288bc2166124b533887/n1/research/openai_november_reproduction_20261201/finite_interfaces/original_graded_clover_reflection.md).
This is a complementary route to x3_chebyshev_source_delocalization_gate.md:
it avoids a global \(F_1/Z\) bound for a **supported polynomial** source,
not for an exact singular projector. It makes no positivity assumption
on the original signed fieldwise Pfaffian.

## 1. Exact supported original EOM

Let \(A=CD\) be the original skew Majorana matrix and \(Q=AA^\dagger\)
(\(Q\) here is a positive squared Dirac matrix, not a supercharge).
For a literal linear odd source \(F(v)=v(U)^T\lambda\) with
gauge-dependent but Grassmann-independent coefficients, define
\[
 v_r=r(Q)v,\quad r(0)=1,\qquad
 p(x)=(1-r(x))/x,\qquad w=A^\dagger p(Q)v .
\]
Here r is a real polynomial of degree J, e.g. the Chebyshev residual
\(r_J\) of the exact delocalization gate. The compact adjoint gauge
covariance of A implies covariance of Q and of this new row. It is
literally a sum of native Majorana fields with original ordered
spatial and temporal Wilson path coefficients. Both electric clover
orientations and all original gauge leaves remain in the coefficients
v before filtering. The filter expands the Berezin support by at most
\(2J\) and its full gauge stencil by the same hop range plus the
original fixed-width source support. Its EOM direction is exactly
\[
             v-v_r=Qp(Q)v=A w .
\tag{1}
\]
There is no inverse on either side, even at a singular field.

For an arbitrary literal spectator Grassmann polynomial P, the
finite Berezin derivative identity applied to
\(\partial_{\lambda_i}[P\,e^{-\lambda^T A\lambda/2}]\)
identifies the correlator with \(F(Aw)\) as the original EOM contact
\(-\int e^{-\lambda^TA\lambda/2}\sum_i w_i\partial_{\lambda_i}P\)
for left Berezin derivatives and written source \(F(Aw)\) before P.
Indeed \(F(Aw)=-w^T A\lambda\) by skewness; an ordering with P
first carries its literal Grassmann permutation sign.
Since w depends only on gauge links, no derivative of w is
produced. On any field if \({\rm supp}\,w\) in fermion labels
misses the support of P, this coefficient is **exactly zero**,
with no division by the Pfaffian. At a collision the derivative
is the required contact and need not vanish. Gauge-dependent
spectator coefficients may overlap the gauge stencil of w without
creating a fermion derivative contact. To stay inside the positive
transfer domain, however, the entire native marked word and its
gauge paths must remain on their assigned half/ordered slabs.
This is an instance of the original EOM source identity appropriate
for a BV calculation: it neither deletes coincident terms nor
inserts a modified regulator.

## 2. Reflection, exact finite-cutoff equality and all parity

Let \(\mathcal R\) be the original unitary spin/time map on
Majorana field labels for the antilinear reflection, using the
actual AP seam change where needed. For the linear coefficient
reflection the map is \(v\mapsto\mathcal R^T\bar v(\theta U)\).
Local action reflection and reversal of a quadratic
Grassmann pair give
\(A(U)=-\mathcal R^T\bar A(\theta U)\mathcal R\).
Equivalently these identities are used on nonwrapping stencil
paths wholly in the two matched open slabs. A convention with
the opposite global sign on A gives the same identity for
the squared matrix. Unitarity yields
\[
 Q(U)\mathcal R^T=\mathcal R^T\bar Q(\theta U).
\]
Thus real polynomial filtering commutes with the literal
canonical reflected row; there is no parity-dependent sign
from this even matrix.

Take a native F whose full support is a compact strictly
positive-time set and whose literal reflected support is at
fine distance d. Choose \(J\) so that supports enlarged by
\(2J\) still lie in their respective strict halves and
\(4J-1<d\). Smearing all local source rows with physical weights
before or after the linear filter gives the same row. For
the full original AP inner product,
\[
  \omega(\Theta F\,F_r)=
  \omega(\Theta F_r\,F)=
  \omega(\Theta F_r\,F_r)=
  \omega(\Theta F\,F).
\tag{2}
\]
One proof is to replace one row at a time with (1), paying
no contact because w has range \(2J-1\) and the other enlarged
row lies farther away. Another proof, verifying the two
filtered ends, uses \(\mathscr C Q=Q^T\mathscr C\) for the
oriented degree-two cofactor \(\mathscr C\); this is a
skew-Takagi identity valid at zeros. The difference is
\(\mathscr C(1-r(Q)^2)\), exactly
\(\operatorname{Pf}(A) A^\dagger\) times a polynomial of degree
\(2J-1\), with range at most \(4J-1\), in the fixed source
sign convention. Thus the EOM difference vanishes fieldwise
without \(F_1\), including at singular gauges.

The companion Hilbert–Schmidt AP reflected proof applies
to these supported sources. A bounded gauge-dependent
coefficient of finite range is first interpreted as a literal
open-half gauge/Berezin observable, with the full path
kernel; it need not factor into individual scalar plaquette
operators. For each fixed cutoff J is finite. Odd-odd
pairings use the ordinary AP trace without an extra swap;
opposite parities vanish, and each finite Gram is positive.
Equation (2) makes \(F_r-F\) an exact null vector of this
physical reflected form. By Cauchy–Schwarz it pairs to
zero with **every** admitted supported history of finite
reflected norm in that form, even when a direct separated-EOM
comparison with that particular history is unavailable.
For several disjoint linear odd slots with enlarged
supports not meeting any spectator slot, the same direct
one-slot-at-a-time EOM derivative proves invariance of
higher source words. This is not a termwise splitting of
the Wick expansion of a higher cofactor. If two enlarged
slots overlap inside one half and are being replaced *inside
a word*, the contact derivative must be retained; nullness
of one linear source does not assert the null space is an
operator-product ideal.

## 3. What this does and does not buy at the actual scale

Choose degree \(J\asymp1/a\) with a sufficiently small
physical collar fraction; the mark width remains a compact
part of the strict half. The Chebyshev polynomial then
strongly suppresses action on singular values above
\(\Lambda\) in the **raw Euclidean row**:
\[
 \|P_{>\Lambda}v_r\|
   \le 2e^{-2J\Lambda/B}\|v\|.
\]
Nevertheless the physical reflected norm of this local
filtered mark is identically the original norm by (2).
This is a same-mass operator result, independent of
\(\log(F_1/Z)\). In particular, a true **physical** uniformly
summable comparison for these bounded-width EOM-filtered
marks between cutoffs, or an actual native marked trial
\(V\) with positive overlap with \(F_r\), transfers without
a global absolute ratio. Precisely, on one original
normalized AP form, if
\(\omega(\Theta V V)\le C\) and
\(|\omega(\Theta V F_r)|\ge c>0\), then
\(\omega(\Theta F F)\ge c^2/C\). Both estimates must use
the original renormalization and exact paths of \(F_r\).
Transfer Schatten or other signed estimates on **this**
source can be substituted; a raw \(\ell^2\) row bound
does not supply them.

Conversely no exact hard projector may be identified with
a supported test using (2): \(P_{>\Lambda}v_r\) and
\(P_{\le\Lambda}v_r\) individually depend on the full time
torus and generally do not lie in a positive half. To
infer smallness of their separate fieldwise cofactor
contributions one still needs the integrated \(F_1/Z\)
bound, or a localized signed estimate of those pieces.
The new result avoids that global ratio only for the
supported filtered observable itself. It defines an
exact EOM class on which a physical RG/transfer estimate
can be proved at near-pole mass. No such estimate or
nonzero norm lower is asserted here, and no score change.

## 4. Time-local spectral splitting with an explicit exponentially small raw tail

There is a second supported filter that uses **only spatial slice
functions and original ordered temporal hops**, rather than a generic
four-dimensional polynomial. Write \(D=B-U_t\) in its original
complementary temporal spin blocks:
\(B=(1+m)I+D_s\) is the block diagonal spatial operator,
\(\operatorname{Re}B=(1+m)I+W_s\), and \(U_t\) is the actual sum
of the two opposite shifts on the complementary constant spin
projectors. It is unitary on the torus with the original spin
closure (a contraction after an open temporal cut). For
\(|m|\le M/\beta\), \(B\) is invertible even if \(D\) has a kernel.
Fix a dimensionless \(\kappa>0\), set \(s=1+\kappa/\beta\), and split
the **left** spatial singular blocks at each slice:
\[
 P_H=\mathbf1_{\{BB^\dagger\ge s^2\}},\qquad
 P_L=I-P_H,\qquad X_H=B^{-1}P_H,\qquad H_t=U_tX_H .
\]
The norm of \(X_H\) is at most \(q=s^{-1}\) by the singular
decomposition, regardless of \(m\) inside the signed cap.
The exact noncommuting order is
\[
                I-DX_H=P_L+H_t,\qquad \|H_t\|\le q.
\tag{3}
\]
For the skew source row set \(y=C^{-1}v\) before applying this
Dirac-side factorization. Iterating (3) only on its high-travel
remainder gives
\[
 \begin{split}
 v &= v_{\rm lo,k}+v_{\rm hi,k}+Aw_k,\\
 v_{\rm lo,k}&=C\sum_{j=0}^{k-1}P_L H_t^j y,\quad
 v_{\rm hi,k}= C H_t^k y,\quad
 w_k=\sum_{j=0}^{k-1}X_H H_t^j y .
 \end{split}
\tag{4}
\]
This is an exact algebraic identity; no inverse of \(D\), division by
a Pfaffian, or temporal winding truncation is used.
Each \(X_H,P_L\) depends only on the original spatial slice fields.
Each \(U_t\) spans one temporal step and carries both original
orientations and complementary spin structure. Thus the support
in time grows by at most k, with all gauge links still inside
the relevant half for k less than the physical collar in lattice
units. The spatial projector can use the entire spatial torus
of its slice; no spatial locality of this spectral projection is
asserted. It is a bounded measurable gauge-covariant slice
operator, so defines actual half-supported source coefficients.
The support of \(w_k\) grows in time by at most \(k-1\).
Equation (1) and its reflected version apply separately to the
literal EOM difference \(Aw_k\) (one does not presume
reflection covariance of a preferred path direction).
Consequently \(F(v)\) and \(F(v_{\rm lo,k}+v_{\rm hi,k})\)
represent the same physical reflected norm and the same bounded
mixed inner products, provided the expanded support is strict.
Two separated source histories may be treated simultaneously
when their enlarged slots remain disjoint.

The explicit support/norm trade is
\[
 \|v_{\rm hi,k}\|\le (1+\kappa/\beta)^{-k}\|v\|,
 \qquad
 \|v_{\rm lo,k}\|\le (1-q)^{-1}\|v\|=O(\beta)\|v\|.
\]
In particular a fixed fraction of a physical temporal collar
allows \(k\asymp a^{-1}\), making the high raw row tail
\(e^{-c/(a\beta)}\). Every retained low probe \(P_L\) lives in
an actual spatial low-energy band: for \(f\in{\rm ran}\,P_L\),
\[
 (1+m)\|f\|^2+\langle f,W_s f\rangle
   =\operatorname{Re}\langle f,B^\dagger f\rangle
   \le s\|f\|^2,
 \quad\text{so}\quad
 \langle f,W_s f\rangle\le (M+\kappa)\|f\|^2/\beta.
\]
By the min–max principle and the pinned [all-field spatial
covariant heat count](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e06f7e5fc21501a25af30fe8ba3a90ac63f25271/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_contractive_cofactors.md),
that subspace has dimension at most \(C(1+N^3\beta^{-3/2})\)
per slice. This is not a sufficient delocalization statement
and not the global four-dimensional \(O(a\log(1/a))\) window.

A usable sufficient estimate independent of \(F_1/Z\) is now a
**native** half-amplitude bound for the actual high-travel mark
\(F(v_{\rm hi,k})\) at its k-dependent width under AP normalization,
plus a lower bound for the retained low-path mark on the same norm.
For example, if the normalized open-half Hilbert–Schmidt norm
were bounded by a polynomial continuum factor times the uniform
raw row norm above, the high mark would vanish, and (4) would
give a genuine suppression in the physical OS norm, not just a
conditional global cofactor screen. The existing local fiber mark
bound does **not** prove this: the ordered high travel probes
depend on multiple spatial slices and include backtracking;
pointwise row contraction alone does not bound that nonlocal
coherent kernel relative to the true signed thermal trace.
Keeping this remaining estimate explicit avoids mistakenly
deducing a gap or nonzero overlap from (4).
