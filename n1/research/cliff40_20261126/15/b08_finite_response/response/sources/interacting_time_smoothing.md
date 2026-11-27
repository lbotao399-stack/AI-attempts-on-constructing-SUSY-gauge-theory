# An interacting long-time bound for the full Ward defect

27 November 2026, Asia/Shanghai. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/b08_force_signal`.
Task: Issue149, original Wilson–Majorana B08 under Issue104.
Scientific parent: `74550a0e38db543b07de0ee34fc4efd85aec0222`, PR166.

## 1. Actual-model statement

Keep the original compact Wilson action, all three adjoint colors and all
four spinor entries, the antiperiodic temporal gluino, the original
`chi,S_0,B_0,c_i,s_i,b_i,tau_i,ell_2`, and the canonical transfer
normalization. No field, state, momentum, source degree, or interaction
is removed. The complete physical integration is performed before the
following estimates. This includes both independent coarse integrations
in each product of amplitudes.

Assume the original positive-transfer domain

\[
\beta=4/g^2>0,\qquad |m|\le1/2592,
\qquad 3\mid N,\quad N\ge18,\quad t=N/3.
\tag{1}
\]

The new estimate is

\[
\boxed{\begin{aligned}
0\le{}&\ell_2\!\left(\mathcal G^{\partial_0^c S_0,\partial_0^c S_0}(t)\right)\\
\le{}&\frac{
-\ell_2\!\left(\mathcal G^{S_0,S_0}(t-\lfloor N/6\rfloor)\right)
+2\ell_2\!\left(\mathcal G^{S_0,S_0}(t)\right)
-\ell_2\!\left(\mathcal G^{S_0,S_0}(t+\lfloor N/6\rfloor)\right)
}{\lfloor N/6\rfloor^2}\\
\le{}&\frac{-\ell_2\!\left(\mathcal G^{S_0,S_0}(t-\lfloor N/6\rfloor)\right)}{\lfloor N/6\rfloor^2}\\
\le{}&\frac{49}{N^2}
\left[-\ell_2\!\left(\mathcal G^{S_0,S_0}(t-\lfloor N/6\rfloor)\right)\right].
\end{aligned}}
\tag{2}
\]

When \(6\mid N\), the last constant is **36**, and the retained
separation is exactly \(N/6\). The first upper bound in (2) retains
all three full selfcorrelations, and is stronger than its last line.
The constants are independent of the gauge coupling, bare mass in (1),
spatial volume, and the physical spectrum. A physical mass gap is not
assumed.

The complete positive Gram theorem of the parent packet then gives

\[
\boxed{\begin{aligned}
|c_1b_2-c_2b_1|^2\le{}&(c_2^2-c_1^2)\Bigg\{
\frac{c_2}{\lfloor N/6\rfloor^2}
\Big[
-\ell_2\!\left(\mathcal G^{S_0,S_0}(t-\lfloor N/6\rfloor)\right)\\
&\hspace{23mm}+2\ell_2\!\left(\mathcal G^{S_0,S_0}(t)\right)
-\ell_2\!\left(\mathcal G^{S_0,S_0}(t+\lfloor N/6\rfloor)\right)
\Big]-s_2^2\Bigg\}.
\end{aligned}}
\tag{3}
\]

Every current amplitude outside an explicitly shifted argument is at
the original time \(t=N/3\). The braces are nonnegative. In particular,
the subtraction \(-s_2^2\) remains inside the estimate; the explicit
mass-parallel term has not been independently bounded and reintroduced.
The original fully interacting determinant obeys the resulting inequality

\[
\boxed{\begin{aligned}
&\left|2(c_1\tau_2-c_2\tau_1)
-(c_1\partial_0^c c_1-c_2\partial_0^c c_2)\right|^2\\
&\quad\le(c_2^2-c_1^2)\Bigg\{
\frac{c_2}{\lfloor N/6\rfloor^2}
\Big[
-\ell_2\!\left(\mathcal G^{S_0,S_0}(t-\lfloor N/6\rfloor)\right)
+2\ell_2\!\left(\mathcal G^{S_0,S_0}(t)\right)\\
&\hspace{65mm}-\ell_2\!\left(\mathcal G^{S_0,S_0}(t+\lfloor N/6\rfloor)\right)
\Big]-s_2^2\Bigg\}.
\end{aligned}}
\tag{4}
\]

This is an actual interacting upper bound after complete integration,
not an identity-reference limit. It controls the full original breaking
source, including its cubic term and every cross term, through the
already established physical Ward identity. It does not establish the
smallness of (4) relative to the squared current Wronskian.

## 2. Exact positive spectral sum, including both thermal orientations

The imported [full physical strip theorem](sources/full_ward_defect_adjoint.md),
equations (10)–(16), supplies the original bounded two-step source
\(T_{S_{0,a}}^{(2)}\), the injective positive transfer \(T\), and
\(Z_N=\operatorname{Tr}_{\rm physical}T^N\).
The label \(a\) in this section is the complete output spinor index.
Write \(\lambda_j>0\) for every eigenvalue of the original transfer
on its complete physical Hilbert space, with multiplicities retained.
The [positive Gram source theorem](sources/physical_defect_gram.md),
equation (12a), is exactly

\[
\begin{aligned}
-\ell_2\!\left(\mathcal G^{S_0,S_0}(u)\right)
={1\over N^3Z_N}\sum_{a,j,k}
\lambda_j^{N-u-2}\lambda_k^{u-2}
\left|\langle k|T_{S_{0,a}}^{(2)}|j\rangle\right|^2,
\qquad 3\le u\le N-3.
\end{aligned}
\tag{5}
\]

This sum is finite as a trace. It contains every ordered pair of
physical states. No one-orientation thermal replacement is made.
The coherent adjoint
\((T_{S_{0,a}}^{(2)})^\dagger=(C\gamma_0)_{ab}T_{S_{0,b}}^{(2)}\)
has an orthogonal spinor matrix. It therefore implies

\[
\sum_a\left|\langle k|T_{S_{0,a}}^{(2)}|j\rangle\right|^2
=\sum_a\left|\langle j|T_{S_{0,a}}^{(2)}|k\rangle\right|^2.
\tag{6}
\]

Consequently the right side of (5) is symmetric under
\(u\mapsto N-u\), and is nonincreasing for \(u\le N/2\).
For completeness, pair the terms \((j,k)\) and \((k,j)\): their
time factor is

\[
2(\lambda_j\lambda_k)^{N/2-2}
\cosh\!\left[(N/2-u)\log(\lambda_j/\lambda_k)\right].
\tag{7}
\]

The hyperbolic cosine is even and nondecreasing in the absolute value
of its argument. This proves both assertions without differentiating
an infinite sum. Diagonal pairs give a constant nonnegative term.
The statement holds for any finite partial sum invariant under exchanging
the two indices and then for the full nonnegative sum by monotone
convergence. These partial sums justify the proof; they do not define
a modified source or a restricted physical model.

The exact centered source identity is

\[
T_{\partial_0^c S_0}^{(4)}
={1\over2}\left(T^2T_{S_0}^{(2)}-T_{S_0}^{(2)}T^2\right).
\tag{8}
\]

Inserting (8) into its positive physical trace gives

\[
\begin{aligned}
&\ell_2\!\left(\mathcal G^{\partial_0^cS_0,\partial_0^cS_0}(t)\right)\\
&={1\over N^3Z_N}\sum_{a,j,k}
\lambda_j^{N-t-2}\lambda_k^{t-2}
\sinh^2\!\left(\log{\lambda_j\over\lambda_k}\right)
\left|\langle k|T_{S_{0,a}}^{(2)}|j\rangle\right|^2.
\end{aligned}
\tag{9}
\]

In particular, the exact multiplier is a hyperbolic sine. Replacing it
by the logarithmic energy difference is not an upper bound.
Equivalently, (9) is one quarter of the positive second difference
of (5) at \(t-2,t,t+2\). This fixes the sign and normalization.

## 3. Scalar inequality and the complete time-domain estimate

For any real \(v\) and integer \(r\ge2\),

\[
\boxed{\sinh^2 v\le{2\bigl(\cosh(rv)-1\bigr)\over r^2}
={4\sinh^2(rv/2)\over r^2}.}
\tag{10}
\]

One proof uses the convex function \(\sinh x\) for \(x\ge0\):
\(\sinh(rx/2)\ge(r/2)\sinh x\). Evenness gives (10) for negative
\(v\). An exact polynomial proof also fixes all coefficients.
The Chebyshev polynomial \(T_r\), defined here only by
\(T_r(\cosh v)=\cosh(rv)\), satisfies

\[
T_r(1+y)
=1+r^2y+\sum_{j=2}^r
{2^j r^2\prod_{h=1}^{j-1}(r^2-h^2)\over(2j)!}\,y^j.
\tag{11}
\]

All coefficients in the sum are positive. Subtracting
\(1+(r^2/2)(2y+y^2)\), the coefficient of \(y\) is zero,
the coefficient of \(y^2\) is
\(r^2(r^2-4)/6\ge0\), and every higher coefficient remains
positive. Set \(y=\cosh v-1\ge0\) to obtain (10).
For \(r=2\), equality holds identically. For any fixed \(r\),
the ratio of the two sides tends to one as \(v\to0\), so the
coefficient \(1/r^2\) in the second-difference estimate cannot be
decreased uniformly over transfer spectra.

At each ordered state pair in (5), its long second difference
multiplies the same positive term by
\(2[\cosh(r\log(\lambda_j/\lambda_k))-1]\).
Apply (10) term by term in (9), with all terms retained. This proves

\[
\begin{aligned}
\ell_2\!\left(\mathcal G^{\partial_0^cS_0,\partial_0^cS_0}(t)\right)
\le{1\over r^2}\Big[
&-\ell_2\!\left(\mathcal G^{S_0,S_0}(t-r)\right)
+2\ell_2\!\left(\mathcal G^{S_0,S_0}(t)\right)\\
&-\ell_2\!\left(\mathcal G^{S_0,S_0}(t+r)\right)\Big],
\quad r\ge2,\quad t-r\ge3,\quad t+r\le N-3.
\end{aligned}
\tag{12}
\]

For (1), use \(r=\lfloor N/6\rfloor\). Then

\[
r\ge3,\qquad t-r\ge3,\qquad t+r\le N/2,
\qquad r\ge N/7.
\tag{13}
\]

To verify the last inequality for all admitted periods, write the
integer \(N/3\) as either \(2h\), \(h\ge3\), or \(2h+1\),
\(h\ge3\). The first case has \(N/r=6\); in the second,
\(N/r=6+3/h\le7\), with equality at \(N=21\).
The monotonicity established from (7) gives

\[
\begin{aligned}
0\le{}&-\ell_2\!\left(\mathcal G^{S_0,S_0}(t-r)\right)
+2\ell_2\!\left(\mathcal G^{S_0,S_0}(t)\right)
-\ell_2\!\left(\mathcal G^{S_0,S_0}(t+r)\right)\\
\le{}&-\ell_2\!\left(\mathcal G^{S_0,S_0}(t-r)\right)
+\ell_2\!\left(\mathcal G^{S_0,S_0}(t)\right)\\
\le{}&-\ell_2\!\left(\mathcal G^{S_0,S_0}(t-r)\right).
\end{aligned}
\tag{14}
\]

Equations (12)–(14) prove (2). None of the shifted separations crosses
a thermal seam or a source contact. The original antiperiodic source
ordering has already entered the exact positive source dictionary (5).

## 4. The connected subtraction and the full cubic defect

The imported [physical Gram theorem](sources/physical_defect_gram.md),
equations (10), (15) and (17), proves

\[
\begin{aligned}
|c_1b_2-c_2b_1|^2
&\le(c_2^2-c_1^2)
\left[c_2\ell_2\!\left(\mathcal G^{\partial_0^cS_0,\partial_0^cS_0}\right)-s_2^2\right],\\
c_2\ell_2\!\left(\mathcal G^{B_0,B_0}\right)-b_2^2
&=c_2\ell_2\!\left(\mathcal G^{\partial_0^cS_0,\partial_0^cS_0}\right)-s_2^2,\\
2(c_1\tau_2-c_2\tau_1)
&=c_1\partial_0^c c_1-c_2\partial_0^c c_2+c_1b_2-c_2b_1.
\end{aligned}
\tag{15}
\]

Here \(c_2\ge0\), \(c_2^2-c_1^2\ge0\), and the first bracket
is nonnegative. Insert (12) into that bracket before estimating it.
This proves (3) and its nonnegative braces, and then (4).
If \(c_2=0\), the entire mixed row of the positive matrix vanishes,
and both sides of (3) are zero; no division by a current is needed.

The second line of (15) is a full integrated physical strip identity.
It includes the linear, cubic, four-fermion cross, and six-fermion
self-source terms of the original \(B_0\). It is not a substitution
inside coincident unintegrated polynomials. The original four-step
strips at \(t=N/3\) and zero are disjoint throughout (1).

As a further exact consequence, the original mass-parallel mixed
amplitude obeys

\[
\begin{aligned}
\lfloor N/6\rfloor^2(b_2+mc_2)^2
=\lfloor N/6\rfloor^2s_2^2
\le c_2\Big[
&-\ell_2\!\left(\mathcal G^{S_0,S_0}(t-\lfloor N/6\rfloor)\right)
+2\ell_2\!\left(\mathcal G^{S_0,S_0}(t)\right)\\
&-\ell_2\!\left(\mathcal G^{S_0,S_0}(t+\lfloor N/6\rfloor)\right)
\Big].
\end{aligned}
\tag{16}
\]

This keeps the exact cancellation with the explicit scalar mass.
It does not assert that the original two-probe Ward mass is this
one mixed amplitude.

All normalized amplitudes in (3) may be replaced by their raw physical
amplitudes. Both sides then acquire the same fourth power of \(Z_N\).
Equation (4) has the same homogeneity. The physical partition therefore
cancels from these inequalities; no new partition lower-bound gate is
introduced.

## 5. What the interacting bound supplies at the original signal scale

Equation (2) supplies an explicit factor \(N^{-2}\) for the squared
divergence source from the full interacting transfer, without assuming
an exponential decay rate. Thus it removes the need to prove a separate
time-derivative power estimate once the unchanged unmarked complete
supercurrent selfcorrelation is controlled at the earlier macroscopic
separation.

For example, if a separate interacting estimate bounds both original
\(c_2(t)\) and
\(-\ell_2\mathcal G^{S_0,S_0}(t-\lfloor N/6\rfloor)\)
at power \(N^{-4}\), then (2) bounds the divergence norm at power
\(N^{-6}\), the braces of (3) at power \(N^{-10}\), and its full
right side at power \(N^{-18}\). Taking the square root gives the
original determinant power \(N^{-9}\). Only the derivative gain has
been proved here. Those two interacting amplitude estimates and the
small relative constant needed against the Wronskian remain unsupplied.
The scalar-shift-invariant subtraction in (3) is retained precisely
because separate absolute estimates need not provide that small constant.

The bound does not prove a determinant margin, critical mass matching,
endpoint signs, a positive physical mass slope, or preservation of the
generated-history domain. B08 remains open and the accepted Wilson
score remains 40.

## 6. Why nonnegative mass marks do not yet prove the response bound

The new inequalities hold at every original real \(m,\beta\) in (1).
They cannot be differentiated into derivative inequalities. The following
exact auxiliary calculation isolates the relevant obstruction even when
the transfer derivative is nonnegative and bounded relatively.

Use the positive two-by-two matrices

\[
\begin{gathered}
T=\begin{pmatrix}1&0\\0&1/4\end{pmatrix},\qquad
T'=\begin{pmatrix}1/2&1/4\\1/4&1/8\end{pmatrix},\qquad
0\le T'\le T,\\
A=\begin{pmatrix}0&1\\1&-1024\end{pmatrix}.
\end{gathered}
\tag{17}
\]

These letters in this subsection denote an explicitly auxiliary transfer
and source; they do not replace any original Wilson variable. For the
actual exponent pair of a two-step source at \(N=18,t=6\),

\[
\begin{aligned}
\operatorname{Tr}(T^{10}AT^4A)&={8193\over1048576},\\
\left.{d\over du}\operatorname{Tr}
\left[(T+uT')^{10}A(T+uT')^4A\right]\right|_{u=0}
&=-{2739529\over1048576}.
\end{aligned}
\tag{18}
\]

For verification, the derivative in (18) is the complete ordered sum

\[
\begin{aligned}
&\sum_{j=0}^{9}\operatorname{Tr}
\left(T^jT'T^{9-j}AT^4A\right)
+\sum_{j=0}^{3}\operatorname{Tr}
\left(T^{10}AT^jT'T^{3-j}A\right).
\end{aligned}
\tag{19}
\]

Its absolute value exceeds
\(14\operatorname{Tr}(T^{10}AT^4A)\), because
\(2739529>14\cdot8193=114702\). Thus the invalid step
“\(0\le T'\le T\), so every full marked product has relative
derivative at most its total number of transfer factors” is explicitly
excluded. All source and transfer factors in (19) remain ordered.

This example is compatible with an odd source on a complete graded
four-state space: replace the transfer and its derivative by the two
block-diagonal copies, and replace the source by
\(\left(\begin{smallmatrix}0&A\\A&0\end{smallmatrix}\right)\).
The trace and its derivative both double, and every state is retained.
The parity grading is \(\operatorname{diag}(I_2,-I_2)\).
It is an algebraic negative control, not a Wilson counterexample.
The original source-map dependence on the mass and coupling must also
be differentiated in any physical response proof. This example neither
excludes a bound using those further identities nor supplies one.

## 7. Exact verification

Run `python3 -I -B verify_interacting_time_smoothing.py --check`.
The script checks:

- every coefficient of the Chebyshev polynomial identity through
  the declared finite degree, including \(r=2\) equality and an
  explicit \(r=1\) failure;
- the complete four-spinor coherent adjoints and both thermal
  orientations in an auxiliary full six-mode Fock space, with all
  64 states and all nonzero odd transition entries retained;
- the centered two-step multiplier, the three long-separated
  selfcorrelations, the full mixed Gram inequality with its connected
  subtraction, and all-period arithmetic for the stated constants;
- the ordered noncommuting response (18), its complete parity-graded
  embedding, and the failure of a same-time replacement or a continuum
  energy multiplier;
- both immutable source file hashes and the frozen certificate.

The written nonnegative full-spectrum proof establishes the
arbitrary-regulator interacting assertion. The finite fixtures check
the displayed algebra; they are not a physical path-integral simulation,
a field truncation used in the theorem, or formal proof-assistant
certification. A separately attributed internal AI review is required.
