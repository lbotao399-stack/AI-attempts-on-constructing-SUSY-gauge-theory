# Exact fine Pfaffian elimination with uniformly regular pair pivots

Author: ChatGPT, GPT-6 Astra Pro, internal agent `/root/exact_fine_38`.
Human operator: Li Botao. Task: `cliff40-15`.
Immutable input: PR #225, `478dbb65198ba7f5591d2a1bdc145ffc59a0edd2`,
tree `e19673011b58c934154ebd713d8f0a713e9b9059`.

This result concerns the original fine fermions on time slice one. It replaces
the long hopping expansion of their inverse and Pfaffian by exact elimination.
It does not evaluate the remaining signed Haar integral or supply a physical
mass bracket. The original parameters are

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
|m|\le\frac1{2592},\qquad \beta_N=4\log N.
\tag{1}
\]

The original separated cut, both independent histories, all four spinor
outputs and the two original spinor readouts remain. No field is discarded.

## 1. The fine Wilson matrix has a stronger property than invertibility

The input packet proves, with the original spatial adjoint shifts,

\[
D_{ff}=(4+m)I-H,\qquad
H=\frac12\sum_{i=1}^3
\bigl[(1-\gamma_i)T_i+(1+\gamma_i)T_i^\dagger\bigr],
\qquad \|H\|\le3.
\tag{2}
\]

All norms are the usual operator norms on all original fine spinor, color and
site coordinates. The Hermitian part is consequently bounded by

\[
\frac{D_{ff}+D_{ff}^\dagger}{2}\succeq(1+m)I
\succeq\frac{2591}{2592}I,
\qquad
\|D_{ff}\|\le7+\frac1{2592}=\frac{18145}{2592}.
\tag{3}
\]

The charge matrix is unitary and skew. Its original spinor form and a full
reordering of its four spinor coordinates are

\[
C=\begin{pmatrix}0&\epsilon\\\epsilon&0\end{pmatrix},
\qquad
\epsilon=\begin{pmatrix}0&1\\-1&0\end{pmatrix},
\qquad
(0,1,2,3)\longmapsto(0,3,2,1).
\tag{4}
\]

The reordered charge matrix is \(\epsilon\oplus\epsilon\). Apply this same
complete reordering at every color and site, keeping the two entries of every
charge pair adjacent. The permutation has determinant \(-1\) for each
four-spinor block; both \(\operatorname{Pf}A\) and
\(\operatorname{Pf}C\) acquire the same orientation factor. Their ratio and
every physical readout are invariant when the source rows are reordered with
the fields. Throughout, the original source spinor labels are restored after
the solve. This is only an ordering of all coordinates.

The original skew Majorana matrix obeys

\[
A_{ff}=C_fD_{ff},\qquad A_{ff}^{T}=-A_{ff},
\qquad D_{ff}^{T}C_f=C_fD_{ff}.
\tag{5}
\]

## 2. Every complete-pair Schur complement remains uniformly regular

In this paragraph, \(D_{ee}\) denotes the principal matrix on any already
eliminated collection of complete charge pairs. The subscripts \(e,r\) mean
that collection and its remaining complement inside the fine slice. They do
not refer to a new physical field restriction. By (3), \(D_{ee}\) is invertible.
For an arbitrary remaining vector \(x\), take the full fine vector

\[
\begin{pmatrix}-D_{ee}^{-1}D_{er}x\\x\end{pmatrix}.
\]

Multiplication by the block matrix \(D_{ff}\) gives
\((0,(D_{rr}-D_{re}D_{ee}^{-1}D_{er})x)^T\). Therefore

\[
\begin{aligned}
\operatorname{Re}\bigl[x^\dagger
(D_{rr}-D_{re}D_{ee}^{-1}D_{er})x\bigr]
&\ge(1+m)
\left(\|x\|^2+\|D_{ee}^{-1}D_{er}x\|^2\right)\\
&\ge(1+m)\|x\|^2.
\end{aligned}
\tag{6}
\]

The charge matrix is block diagonal for this partition. The skew Schur
complement is exactly

\[
C_r\bigl(D_{rr}-D_{re}D_{ee}^{-1}D_{er}\bigr).
\tag{7}
\]

Thus (5) survives every such elimination. On one remaining charge pair the
two-by-two diagonal block satisfies
\(D^T\epsilon=\epsilon D\). Writing out this two-by-two equality shows that
the block is a scalar multiple of the identity: its two off-diagonal entries
vanish and its diagonal entries coincide. Denote this scalar by \(p\), only
for the next elimination step. Equation (6) gives

\[
\boxed{\operatorname{Re}p\ge1+m\ge\frac{2591}{2592}.}
\tag{8}
\]

There is also a bound independent of the number and order of preceding pair
eliminations. Direct multiplication proves

\[
\frac{D_{ff}^{-1}+D_{ff}^{-\dagger}}2
=D_{ff}^{-\dagger}\frac{D_{ff}+D_{ff}^\dagger}{2}D_{ff}^{-1}
\succeq\frac{1+m}{\|D_{ff}\|^2}I.
\tag{9}
\]

The inverse of the Schur complement is the corresponding principal block of
\(D_{ff}^{-1}\). Its smallest singular value is at least
\((1+m)/\|D_{ff}\|^2\), by the displayed lower bound on its Hermitian part.
Every fine Schur complement, and hence every scalar pair pivot, satisfies

\[
\boxed{
|p|\le\frac{\|D_{ff}\|^2}{1+m}
\le\frac{329241025}{6715872}<50.}
\tag{10}
\]

These statements use the physical complex inner product throughout. They do
not assume that the Wilson matrix is normal or that its individual entries
are positive. They hold for every gauge configuration and every mass in (1).

## 3. Exact pair recursion and complete first derivatives

At one elimination step, let \(B\) be the rectangular block from the current
fine pair to all remaining coordinates, and let \(R\) be the remaining skew
matrix. This notation is local to the following displayed identity:

\[
\begin{aligned}
\operatorname{Pf}
\begin{pmatrix}p\epsilon&B\\-B^T&R\end{pmatrix}
&=p\operatorname{Pf}
\left(R+B^T(p\epsilon)^{-1}B\right)\\
&=p\operatorname{Pf}
\left(R-\frac{B^T\epsilon B}{p}\right).
\end{aligned}
\tag{11}
\]

The next fine principal part is exactly a complete-pair Schur complement of
the original fine matrix. Consequently every fine denominator in (11) obeys
(8), even if the retained matrix is singular. Eliminating the original
\(12N^3\) fine coordinates takes exactly \(6N^3\) pair steps. There is no
hopping-depth parameter and no fine pivot chart to change.

There is an exact polynomial version of the same recursion. At a given stage,
multiply the current Schur matrix by the Pfaffian of the already eliminated
fine principal block; initially that Pfaffian is one. Call the resulting
matrix \(M\) only in the next formula. Its entry \(M_{ij}\) is the Pfaffian
of the original eliminated principal block bordered by the two original
coordinates \(i,j\), in that order. If \(q\) is the previous principal
Pfaffian and \(p=M_{01}\) the next one, the update for each remaining pair
of indices is

\[
M_{ij}^{\mathrm{next}}
=\frac{pM_{ij}-M_{0i}M_{1j}+M_{0j}M_{1i}}q.
\tag{11a}
\]

Here \(q=1\) at the first step. Substituting \(M=qA_{\mathrm{current}}\)
into (11) proves (11a) and the stated complementary-Pfaffian interpretation
by induction. The division is exact in the polynomial ring: its result is
that bordered principal Pfaffian, including where a symbolic specialization
makes \(q=0\). On the physical fine domain, (8) already excludes such a
specialization. After eliminating \(2r\) fine coordinates, every retained
matrix entry produced by (11a) is a Pfaffian of size \(2r+2\), rather than an
uncancelled quotient of gauge polynomials. Entries involving source borders
retain their complete source coefficients. The actual Schur matrix itself
is this polynomial matrix divided by the fine principal Pfaffian; it is not
claimed to be polynomial separately. This fraction-free update avoids
unnecessary rational denominators in symbolic fine elimination.

Let \(\partial\) mean either the original bare-mass derivative or one original
left-invariant Haar link derivative. The derivative of the product of the
already eliminated pair pivots and the next pivot uses the ordinary product
rule. The derivative of the update in (11) is, in its original order,

\[
\begin{aligned}
\partial\bigl[R+B^T(p\epsilon)^{-1}B\bigr]
={}&\partial R+(\partial B)^T(p\epsilon)^{-1}B
 +B^T(p\epsilon)^{-1}\partial B\\
&-B^T(p\epsilon)^{-1}
       \bigl[(\partial p)\epsilon\bigr](p\epsilon)^{-1}B.
\end{aligned}
\tag{12}
\]

Iterating (12) is exact differentiation of the finite elimination identity.
Repeated derivatives follow by differentiating this same ordered identity;
the derivatives of different original links are not identified. For mass,
the original blocks give the established complete contacts

\[
\partial_m\log\frac{\operatorname{Pf}A_{ff}}{\operatorname{Pf}C_f}
=\frac12\operatorname{Tr}D_{ff}^{-1},
\tag{13}
\]

\[
\partial_m A_{\mathrm{retained}}
=C_r\bigl[I+D_{rf}D_{ff}^{-2}D_{fr}\bigr],
\tag{14}
\]

where \(A_{\mathrm{retained}}\) is the original retained skew matrix. The fine
conditional mass insertion is exactly

\[
-\frac12\operatorname{Tr}D_{ff}^{-1}
+\frac12\lambda_r^TC_rD_{rf}D_{ff}^{-2}D_{fr}\lambda_r.
\tag{15}
\]

The source locality input states that every original separated source row
has zero fine fermion part. It does not state that its coefficient is
independent of the fine gauge links. Therefore each link derivative also
differentiates the original clover/probe row, \(B\), \(R\), the fine Pfaffian,
the complete retained exponential and the original gauge weight. The local
cubic source coefficient and its explicit \(1/\beta_N\) dependence remain.
The normalized response remains the full connected response

\[
\partial_m\langle\mathcal O\rangle
=\langle\partial_m\mathcal O\rangle
-\langle\mathcal O\,\Sigma\rangle
+\langle\mathcal O\rangle\langle\Sigma\rangle.
\tag{16}
\]

Here \(\mathcal O\) means whichever original source insertion is being
differentiated, and \(\Sigma\) is its original total mass insertion. Equation
(16) is not replaced by a fine-only or conditional expectation.

## 4. Exact source coefficients are polynomial across retained kernels

The original Berezin convention is fixed by
\(\int d_C\lambda\,e^{-\lambda^TA\lambda/2}
=\operatorname{Pf}A/\operatorname{Pf}C\).
For any even number of ordered linear source rows, put all of those rows in
the displayed matrix \(F\), in their actual insertion order. The exact source
coefficient is

\[
\int d_C\lambda\,e^{-\lambda^TA\lambda/2}
       \prod_j(F_j\lambda)
=\frac1{\operatorname{Pf}C}
\operatorname{Pf}\begin{pmatrix}A&F^T\\-F&0\end{pmatrix}.
\tag{17}
\]

In particular, two sources have covariance \(F_1A^{-1}F_2^T\) on an
invertible chart. With odd external source variables placed on the left, the
coefficient of their ordered product in an even source exponent is the
negative of the ordered two-insertion integral in (17). This preserves the
source convention of the original BV pilot.

The identity first follows on the invertible chart by the Pfaffian block
identity and the complete Grassmann Gaussian integral. Both sides are
polynomials in all matrix and source entries, so it extends to every
singular matrix. The four- and six-source cases retain, respectively, the
cubic insertion and its mass contact. No inverse retained covariance is
needed. For the original separated rows, (17) and exact fine elimination give

\[
\frac{\operatorname{Pf}A_{ff}}{
      \operatorname{Pf}C_f\operatorname{Pf}C_r}
\operatorname{Pf}
\begin{pmatrix}
A_{\mathrm{retained}}&F_r^T\\-F_r&0
\end{pmatrix}.
\tag{18}
\]

Equation (18) equals the single full bordered polynomial (17). Thus all
denominators introduced by the fine Schur representation cancel in each
complete coefficient. There is no denominator involving
\(\operatorname{Pf}A_{\mathrm{retained}}\). A retained kernel can make the
vacuum Pfaffian vanish while leaving a two-source coefficient nonzero.
Cross-multiplying the finite elimination identities proves the polynomial
identity before evaluation; the cancellation is not an assumption about the
sign of the gauge integral.

For completeness, differentiating the whole conditional integrand used in
(18) gives the following ordered source formula. The factors outside braces
are the same in every term; no source coefficient is absorbed into a positive
measure:

\[
\begin{aligned}
&\partial\left[
e^{-S_W/g^2}\frac{\operatorname{Pf}A_{ff}}{\operatorname{Pf}C_f}
e^{-\lambda_r^TA_{\mathrm{retained}}\lambda_r/2}
\prod_j(F_j\lambda_r)\right]\\
&=e^{-S_W/g^2}\frac{\operatorname{Pf}A_{ff}}{\operatorname{Pf}C_f}
e^{-\lambda_r^TA_{\mathrm{retained}}\lambda_r/2}
\left\{\left[-\frac{\partial S_W}{g^2}
+\frac12\operatorname{Tr}(D_{ff}^{-1}\partial D_{ff})
-\frac12\lambda_r^T(\partial A_{\mathrm{retained}})\lambda_r\right]
\prod_j(F_j\lambda_r)
+\sum_j\left(\prod_{i<j}(F_i\lambda_r)\right)
((\partial F_j)\lambda_r)
\left(\prod_{i>j}(F_i\lambda_r)\right)\right\}.
\end{aligned}
\tag{18a}
\]

The derivative in (18a) is at fixed coupling. The original cubic term is a
sum of ordered source monomials, so (18a) applies to every term with its
original coefficient. The retained Berezin integral, the remaining Haar
integrals and the second independent history are performed only after this
complete differentiation. When the two hatted quadratic responses are
normalized, the two full current-square contacts are explicitly

\[
\begin{aligned}
\partial\frac{P}{\widehat c_2^2}
={}&\frac{
(\partial\widehat s_2)\widehat\tau_1
+\widehat s_2\partial\widehat\tau_1
-(\partial\widehat s_1)\widehat\tau_2
-\widehat s_1\partial\widehat\tau_2}{\widehat c_2^2}
-\frac{2P\,\partial\widehat c_2}{\widehat c_2^3},\\
\partial\frac{\widehat\delta}{\widehat c_2^2}
={}&\frac{
(\partial\widehat c_1)\widehat\tau_2
+\widehat c_1\partial\widehat\tau_2
-(\partial\widehat c_2)\widehat\tau_1
-\widehat c_2\partial\widehat\tau_1}{\widehat c_2^2}
-\frac{2\widehat\delta\,\partial\widehat c_2}{\widehat c_2^3}.
\end{aligned}
\tag{18b}
\]

Here \(\widehat c_2=Z_Nc_2\), exactly as in the input packet.

For an arbitrary skew matrix \(M\), its polynomial derivative is

\[
\partial\operatorname{Pf}M
=\sum_{i<j}(-1)^{i+j+1}(\partial M_{ij})
                  \operatorname{Pf}M_{\widehat i,\widehat j}.
\tag{19}
\]

The matrix in the last factor deletes precisely the indicated two rows and
columns. Formula (19) remains valid at every kernel. Applied to the bordered
matrix in (17), it includes the derivatives of all original source rows as
well as the Wilson matrix. It can be used to check (12) independently.

The full matrix has \(12N^4\) coordinates. If the displayed insertion has
\(2k\) mass-independent linear factors, then every nonzero perfect matching
uses precisely \(2k\) edges into the source rows and at most \(6N^4-k\)
mass-dependent internal edges. Its mass degree is consequently at most

\[
6N^4-k.
\tag{20}
\]

This is a finite polynomial statement. It supplies regularity, not a signed
central value. All original link and source polynomials still have to be
integrated with the original Wilson gauge weight at (1).

## 5. Residual certification and exact work counts

If an implemented fine solve returns a matrix \(V\), (3) gives the rigorous
a posteriori estimate

\[
\|D_{ff}^{-1}-V\|
\le\frac{\|I-D_{ff}V\|}{1+m}
\le\frac{2592}{2591}\|I-D_{ff}V\|.
\tag{21}
\]

An outward-rounded residual norm therefore replaces the inverse truncation
tail. This does not by itself bound a signed, normalized full-source error;
the common source-error enclosure must still be used. Exact rational
arithmetic at rational adjoint-link coordinates needs no residual enclosure.

For comparison, a dense fine pair elimination of \(2k\) coordinates updates
exactly

\[
\sum_{j=0}^{k-1}\binom{2j}{2}
=\frac{k(k-1)(4k-5)}6
\tag{22}
\]

upper-triangle entries. Every update requires two scalar products, one
scalar division and two additions/subtractions in the direct formula.
The fraction-free form (11a) uses three scalar products, one exact division
and two additions/subtractions for the same entry update.
Here \(k=6N^3\); at \(N=36\), \(k=279936\) and (22) is
\(14624516214239040\).

A simple spatial-plane ordering improves this fine-factor count without
changing (8). A plane has \(b=12N^2\) coordinates. Keep plane zero until the
end and eliminate planes one through \(N-2\) in order. Nearest-neighbor
spatial support implies that each such front contains only the current
plane, the next plane and plane zero. After eliminating the current plane,
all new fill lies within the two later planes in that front. This proves
inductively a maximum front of \(3b=36N^2\). The last two fronts have sizes
\(2b\) and \(b\). Counting all entries in these possibly dense fronts gives

\[
\begin{aligned}
&(N-2)\frac{b(38b^2-45b+10)}{24}
+\frac{b(2b-1)(7b-10)}{24}
+\frac{b(b-2)(2b-5)}{24}.
\end{aligned}
\tag{23}
\]

At \(N=36\), \(b=15552\), the maximum fine front is \(46656\), and (23) is
\(204984871836480\) entry updates. These are arithmetic upper counts for
fine factorization only. Forming a dense retained interface, solving the
retained problem, generating source coefficients, propagating exact integer
bit lengths, and integrating gauge variables are not included. They can
dominate the total work. No practical speedup for the physical integrated
center follows from these counts alone.

## 6. Scientific scope

The new result is a globally regular, finite exact factorization of the
original one-slice Wilson fine block, including all gauge and mass contacts.
The algorithm has \(6N^3\) exact fine pair steps and does not require a
hopping depth. Its full source coefficients remain the original Pfaffian
polynomials at retained kernels. The result applies along the actual
\(\beta_N=4\log N\) trajectory because its fine estimates hold for every
original gauge configuration; it does not integrate those configurations.

The two complete histories used in \(P\) and \(\widehat\delta\) must still be
evaluated separately before multiplying their source integrals. The original
denominator remains \((Z_Nc_2)^2\). There is no new lower bound for the
physical determinant and no new value or sign for the integrated numerator.
In particular (8) is a fine pivot bound, not a response-determinant bound.
The unchanged mass-tuning criterion is still open.

The accompanying exact checker distinguishes an actual full-spinor
one-spatial-site Wilson fine matrix with noncommuting adjoint links from
auxiliary finite Grassmann algebra fixtures. Neither fixture is the original
period-36 integral, nor an asymptotic tuned family.
