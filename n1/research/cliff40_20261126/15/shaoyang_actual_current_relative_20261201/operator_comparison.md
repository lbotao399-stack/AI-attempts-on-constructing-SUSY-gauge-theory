# Positive block comparison for the complete actual-current band
## Attribution and source pins

Human operator: Guo Shaoyang. Research contributor: ChatGPT, GPT-6 Astra Pro,
`/root/relative_operator`. Internal AI mathematical contribution, not an
independent review of its own result. Issue #149, cliff40-15, original
Wilson–Majorana B08.3. Existing human owner Li Botao is unchanged.

Base main `e071c72aa4c73ff5faa50a160e38365ca1f70cc9`.
Input #242: `fbf6871ce7471c00c9fff0694faa8bd5a1161cc2`,
`n1/research/cliff40_20261126/15/shaoyang_thermal_midband_20261201/README.md`,
sections 1–3.
Input #239: `890995fbbfb84c8b839ad648dcfa45799e28498f`,
`n1/research/cliff40_20261126/15/b08_bv_electric_row_20261129/electric/complete_integrated_electric_row_bound.md`,
equations (4), (9), (18), and
`n1/research/cliff40_20261126/15/b08_bv_two_gap_20261129/commutator/full_density_propagated_commutators.md`,
equations (13)–(15), (22).

**New result:** an inverse-free positive block-operator certificate that
implies the literal fixed-band inequality \(b<g_0\). It gives a concrete
operator-level sufficient condition, not a proof that the physical Wilson
operators satisfy that condition. A complete exact finite certificate and
two negative controls are supplied. No original physical integral is
evaluated, no band is narrowed, and no B08 score or status is changed.

## 1. Complete comparison space

Keep all source, density, contact, spinor, momentum and thermal data of the
two input papers, including \(N=3t\), \(t\ge12\),
\(|m|\le1/2592\), and \(\beta_N=4\log N\). Write
\(M_X=(T_{X_a})_{a=1}^4:\mathcal H\to\mathbb C^4\otimes\mathcal H\) for
the full marked column and put
\[
 \mathcal C_X=(I_4\otimes T)M_X-M_XT.
\]
The exact form in #239 (9) is
\[
 \|\mathcal C\|_D^2=
 \frac1{4N^3Z_N}\sum_{j=0}^{t-1}
 \left(\|\mathcal C\|_{2t-3-j,t-3+j}^2+
       \|\mathcal C\|_{2t-4-j,t-2+j}^2\right),                 \tag{1}
\]
where
\[
 \|\mathcal C\|_{p,q}^2
 =\operatorname{Tr}\bigl(\mathcal C^\dagger
                 (I_4\otimes T^p)\mathcal C T^q\bigr).
\]
Thus \(\|\mathcal C_X\|_D^2=Q(X,X)\).
Both trace families are retained, every power is nonnegative, and every
common-momentum state of the original physical Hilbert space is present.
Products of different scalar readouts still have independent histories.
The polarized version of (1) defines all mixed terms below.

Fix the prescribed band \(I=[\ell,h]\), \(0<\ell<h\), once, and write
\(k_0=d_t(\ell)>0\), \(d_t(u)=\sinh(u)\tanh(tu/2)\).
Only as a comparison vector, define the full spectral multiplier
\[
 (M_J)_{a,rs,p}
 ={\bf1}_{I}(|\log(r/s)|)
       \sqrt{\frac{k_0}{d_t(|\log(r/s)|)}}\,(M_\chi)_{a,rs,p}. \tag{2}
\]
The multiplier is zero outside \(I\), including at zero gap; its value on
\(I\) lies in \((0,1]\). This is a contraction on the diagonal weighted
spectral Hilbert space, not an assertion that an arbitrary bounded
entrywise multiplier acts boundedly on all physical operators. It is
symmetric in \(r,s\), so it preserves the complete coherent-adjoint
structure. Equation (2) is not substituted for
any physical source or observable. The actual \(c_2,G,B\) and their zero-gap
and out-of-band terms remain unchanged.

The exact spectral weights of #242 give
\[
 \|\mathcal C_J\|_D^2
 =k_0 H_I(\chi,\chi)=g_0c_2=:K_I.                            \tag{3}
\]
This is a metric identity, not an assumed lower-band-mass estimate. The
physical input supplies \(B>0\). If the complete certificate below holds,
(7) itself implies \(K_I>0\), so an independent strictly positive band
mass hypothesis is unnecessary. Before that certificate is established,
no positive band mass is asserted. The spectral sum in (2) keeps every
original momentum; no physical spectral value is assigned.

## 2. Positive block-operator certificate

Suppose bounded complete operators \(V_1,\ldots,V_r\) on
\(\mathbb C^4\otimes\mathcal H\), \(W_1,\ldots,W_r\) on \(\mathcal H\),
and a complete residual \(\mathcal E\) satisfy the exact identity
\[
 \mathcal C_B=\sum_{\nu=1}^r V_\nu\mathcal C_JW_\nu
                        +\mathcal E.                       \tag{4}
\]
All operators act on the original physical space. In infinite dimension,
interpret \(\mathcal C_J\) in the completion of finite-rank spectral
columns under (1). The estimate (9) extends the comparison map to that
completion. The equality (4) is required in that weighted Hilbert space.
It is not inferred merely from formal entries of a Schur multiplier.
Any additional source-level identity in section 3 must separately have a
common dense domain on which all its displayed products are defined.

For every pair \((p,q)\) occurring in (1), require the two positive
operator inequalities
\[
 \bigl[V_\mu^\dagger (I_4\otimes T^p)V_\nu\bigr]_{\mu,\nu=1}^r
 \preceq \alpha_p\,\operatorname{diag}_{\nu=1}^r(I_4\otimes T^p),
 \qquad
 \sum_{\nu=1}^r W_\nu T^qW_\nu^\dagger\preceq\beta_qT^q.     \tag{5}
\]
No \(T^{-1}\), inverse spectral gap, pointwise gauge probability, or
unweighted source envelope occurs. Off-diagonal blocks in the first
inequality are essential.

Set
\[
 \kappa^2=\max_{(p,q)\text{ in }(1)}\alpha_p\beta_q,\qquad
 \|\mathcal E\|_D\le\eta\sqrt{K_I}.                          \tag{6}
\]
Then
\[
 \boxed{B\le(\kappa+\eta)^2K_I,\qquad
        \frac b{g_0}\le(\kappa+\eta)^2.}                    \tag{7}
\]
Consequently the verifiable condition
\[
                 \kappa+\eta<1                            \tag{8}
\]
supplies exactly \(g_0>b\) to #242, on this same fixed band. Indeed the
inherited physical \(B>0\), together with (7), first forces \(K_I>0\);
then \((\kappa+\eta)^2<1\) makes \(B<K_I\). The second inequality in
(7) is used only after this positivity is known.

**Proof.** Put \(\Phi(C)=\sum_\nu V_\nu C W_\nu\).
Expand its full square before applying (5):
\[
 \Phi(C)^\dagger L_p\Phi(C)
 =\sum_{\mu,\nu}W_\mu^\dagger C^\dagger
                 V_\mu^\dagger L_pV_\nu CW_\nu,
 \quad L_p=I_4\otimes T^p.
\]
The block inequality, applied to the column of operators
\((CW_\nu)_\nu\), bounds this by
\(\alpha_p\sum_\nu W_\nu^\dagger C^\dagger L_pCW_\nu\).
Multiplication by \(T^q\), positive trace, and cyclicity give
\[
 \|\Phi(C)\|_{p,q}^2
 \le\alpha_p\operatorname{Tr}
      \left(C^\dagger L_pC\sum_\nu W_\nu T^qW_\nu^\dagger\right)
 \le\alpha_p\beta_q\|C\|_{p,q}^2.                            \tag{9}
\]
First prove this for finite-rank spectral columns. Their differences
satisfy the same estimate; after summing (1), the comparison map extends
continuously to its weighted Hilbert completion. Thus the argument uses
no unjustified monotone limit of signed cross terms.
Summing both inherited families in (1), and then the norm triangle for
the exact residual in (4), proves (7) using (3). Every mixed product
has already occurred in the first line of the proof.

The exact original identity \(R=G-Q(\chi,\chi^B)\) retains both mixed
traces. Equations (3), (7), and \(K_I\le G\) imply
\[
 \frac RG\ge1-(\kappa+\eta)\sqrt{K_I/G}\ge1-\kappa-\eta>0.
\]
Only on the original \(P=0\) set, #239 (18) therefore gives
\[
                   \delta/W\ge1-\kappa-\eta.               \tag{10}
\]
No off-\(P=0\) determinant sign or tuning existence is asserted.

## 3. Both external legs and all residual cross terms

A source-level factorization cannot silently be used as (4). If an actual
complete identity is
\[
 M_B=\sum_\nu V_\nu M_JW_\nu+\mathcal R,
\]
the product rule gives exactly
\[
 \mathcal E=
 \underbrace{\sum_\nu[I_4\otimes T,V_\nu]M_JW_\nu}_{\mathcal E_L}
 +\underbrace{\sum_\nu V_\nu M_J[T,W_\nu]}_{\mathcal E_R}
 +(I_4\otimes T)\mathcal R-\mathcal R T.                     \tag{11}
\]
The last term includes any unmatched magnetic transitions outside the
fixed band. None may be deleted because (2) is band-supported.
Even with \(\mathcal R=0\), the correct norm is
\[
 \|\mathcal E_L+\mathcal E_R\|_D^2
 =\|\mathcal E_L\|_D^2+\|\mathcal E_R\|_D^2
   +2\operatorname{Re}\langle\mathcal E_L,\mathcal E_R\rangle_D. \tag{12}
\]
For nonzero \(\mathcal R\), its two additional mixed pairings are also
retained. If only separate upper bounds are available, the norm triangle
is valid; replacing the squared norm by the sum of separate squares is
not valid without proving the sign of the mixed pairing.

The complete electric and magnetic kernels of #239 (13)–(15) already
include the original left and right density/source derivatives and
both exterior \(T\)'s. Equations (4), (5), (11) must use those complete
columns. They are not justified by dropping either external leg or by
keeping only the principal electric derivative. A one-cut CAR square
bound has no implication (5) for the propagated columns by itself.

## 4. Exact finite certificate and negative controls

The verifier is standard-library rational arithmetic. Its four-source,
two-common-momentum auxiliary example has full positive transfers
\[
 T_1=\operatorname{diag}(1,1/2,1,1/2),\qquad T_2=(3/4)T_1.
\]
All source operators are parity-odd selfadjoint \(4\times4\) matrices
with generic nonzero equal-gap and unequal-gap entries. Marks are the
full \(T_jO_aT_j\). Both thermal orientations and all ordered states,
including every zero-gap term of \(c_2\), are computed at \(t=12,13\).
The single fixed band is \(I=[\log2,2\log2]\).

Let \(S\) exchange the two parity blocks, so \(S^\dagger=S\), \(S^2=I\),
and \([S,T_j]=0\). Set
\[
 V_1=I/2,\quad V_2=(I_4\otimes S)/2,\qquad
 W_1=I/2,\quad W_2=S/2.
\]
The block defect in (5) for \(\alpha_p=1/2\) factors exactly as
\[
 \frac14\binom I{-S}T_j^p\begin{pmatrix}I&-S\end{pmatrix}\succeq0
\]
on each output block, and the right sum is exactly \(T_j^q/2\).
Thus \(\kappa=1/2\), \(\eta=0\). The commutator identity uses all sources;
the difference between \(M_\chi\) and \(M_J\) commutes with \(T\).
The exact outputs are
\[
                B/G=9/64,\qquad R/G=23/32.
\]
The finite example proves that the operator certificate can be met and
checks its constants. It supplies no Wilson physical values.

Negative control one: \(V_1=V_2=I\), \(W_1=W_2=I/2\), so
\(\Phi(C)=C\). Keeping only the diagonal blocks would give the false
choice \(\alpha_p=1,\beta_q=1/2\), hence the false conclusion
\(\|\Phi(C)\|_D^2\le\|C\|_D^2/2\). The full block requires
\(\alpha_p=2\), restoring the sharp coefficient one.

Negative control two uses an energy-swapping parity-preserving
\(V=W\), so both commutators in (11) are nonzero. The exact product rule,
nonzero residual cross term, and failure of either one-leg deletion
are checked. A second fixture has \(\mathcal E_L=\mathcal E_R=\mathcal C\),
so its true residual square is \(4\|\mathcal C\|_D^2\) while dropping the
cross term falsely gives \(2\|\mathcal C\|_D^2\). Both signs of the
residual cross pairing are therefore retained in the tests. These are
auxiliary algebraic counterexamples only.

## 5. Physical estimate still missing

The physical magnetic/full-current columns in the two source pins are
known explicitly, but neither source pin provides an exact comparison
factorization satisfying (4)–(6) with \(\kappa+\eta<1\), or a quantitative
actual band mass. This note has not proved such a physical factorization.
The unitary \(S\) of the finite certificate is an auxiliary device; no
invariance of the actual Wilson transfer under that operator is assumed.

The next physical task is to exhibit complete \(V_\nu,W_\nu\) for the
actual #239 kernels, prove (5) at every original arc power, and control
the full (11) relative to the same \(K_I\). A negative kernel-support
test can reject a proposed factorization before any bounds are taken.
Pointwise coefficient control, source-free anticommutator estimates,
or a new narrower band do not discharge these obligations.

No interacting Haar integral, uniform physical comparison, endpoint
sign, root, mass trajectory, cross-scale theorem, Lean build, external
human review, or scoring change is claimed.
