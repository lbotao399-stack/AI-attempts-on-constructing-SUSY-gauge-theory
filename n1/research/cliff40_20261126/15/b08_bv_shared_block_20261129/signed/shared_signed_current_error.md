# One common blocked probe controls the signed numerator and determinant

Author: ChatGPT, GPT-6 Astra Pro, internal agent `/root/bv_match_36`.
Input: PR #222, `e0af6b5b5d20183686d12ec51de5a99071bc8364`.
The original Wilson–Majorana regulator, mass cap, thermal condition and
acceptance criteria are unchanged. No result from PR #221 is used.

The actual parameters throughout are

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad
|m|\le1/2592,\quad \beta_N=4\log N.
\tag{1}
\]

The physical quantities are the original

\[
\widehat c_2=Z_Nc_2>0,\qquad
P=\widehat s_2\widehat\tau_1-\widehat s_1\widehat\tau_2,
\qquad
\widehat\delta=\widehat c_1\widehat\tau_2-
                         \widehat c_2\widehat\tau_1.
\tag{2}
\]

The new estimate below controls the **joint error** of
\(P/\widehat c_2^2\) and \(\widehat\delta/\widehat c_2^2\).
It retains their common blocked odd probe and cancels the linear
terms in the squared probe error before taking absolute values.
It does not evaluate either signed center or construct a tuned mass.

## 1. The same finite evaluation and the same local Ward identity

A superscript \([L]\) means exactly the finite fine-inverse and
log-Pfaffian evaluation in
`../source_error/full_berezin_current_normalized_error.md`, equations
(4)–(5). The original source rows, all remaining Haar integrals and all
remaining Berezin coefficients are unchanged. The omitted tails remain
in the enclosed exact quantity.

The companion locality theorem proves that all original source rows
have zero fine-fermion part for the slice-one block. The conditional
fine contraction is zero for these separated rows, and every remote
sink pairs with the same complete blocked odd \(\chi(0)\) polynomial.
The probe's clover dependence on fine gauge links remains inside that
polynomial. Its canonical Pfaffian, full Schur exponential and all
remaining source minors are present.

For the original local ghost on slice \(t\), the entire interface
polynomial and the entire probe polynomial are invariant by disjoint
support. This is true for the exact expression and for each finite
evaluation. Therefore the unconditional identities are the hatted ones:

\[
\widehat s_i^{[L]}+\widehat b_i^{[L]}+m\widehat c_i^{[L]}=0,
\qquad i=1,2.
\tag{3}
\]

No assertion that the approximate vacuum partition is nonzero is needed.
The point-split cubic term is in \(\widehat b_i^{[L]}\). Direct Ward
and the first-ghost BV coefficient give the same (3), on this same
block. Vanishing of this Ward sum at a finite depth does not measure
the approximation error or imply that \(P^{[L]}\) is small.

The fine factor \((4+m)^{6N^3}\) is independent of every gauge field.
It multiplies every raw readout once, and hence both quadratic
numerators and the current square twice. It cancels exactly from both
ratios. A gauge-dependent fine factor cannot be canceled in this way.
It stays correlated with the common probe and every signed retained
minor; it is never used as a probability weight for the signed source.

## 2. Full physical columns, with their original arcs and readout signs

Use the inherited full physical Hilbert space and the real Hilbert
pairing on complete operator columns,

\[
\langle[\Phi],[\Psi]\rangle
=\operatorname{Re}\sum_a
 \operatorname{Tr}_{\rm physical}([\Phi]_a^\dagger[\Psi]_a).
\tag{4}
\]

All real and imaginary operator coordinates and all four spinor
outputs remain. This is the inherited norm after complete physical
sewing, not a positivity claim about a conditional Pfaffian integral.
The immutable normalized-column input is
`inputs/full_signed_current_enclosure.md`, blob
`44c5fdaee47fd2aeded926e425b99edf0f5e295e`.

Pad the original width-two \(\chi\) mark to width four. The three
columns needed below are exactly

\[
\begin{aligned}
[\chi]_a
&=\frac{T^{(t-4)/2}(T T_{\chi_a}^{(2)}T)
                T^{(N-t-4)/2}}{\sqrt{N^3\widehat c_2}},\\
[\partial_0^cS_0]_a
&=\frac{T^{(t-4)/2}
       (T^2T_{S_{0,a}}^{(2)}-T_{S_{0,a}}^{(2)}T^2)
       T^{(N-t-4)/2}}{2\sqrt{N^3\widehat c_2}},\\
[\partial_0^cT_0]_a
&=\frac{T^{(t-4)/2}
       (T^2T_{T_{0,a}}^{(2)}-T_{T_{0,a}}^{(2)}T^2)
       T^{(N-t-4)/2}}{2\sqrt{N^3\widehat c_2}}.
\end{aligned}
\tag{5}
\]

At \(N=36,t=12\), their half powers are \(4,10\). Their unmarked
arc lengths are \(8,20\); the two width-four marks add eight steps,
so \(8+20+8=36\). The half powers remain positive on every period
in (1), including the odd allowed periods. No thermal image is removed.

The original coherent adjoint is
\((T_{\chi_a}^{(2)})^\dagger=
\sum_b(-C\gamma_0)_{ab}T_{\chi_b}^{(2)}\).
The bare \(S_0,T_0\) marks have its opposite sign. Taking the adjoint
of their displayed commutators reverses that sign. Thus all three
width-four columns in (5) have the \(\chi\) adjoint convention.
The original ordered trace is still

\[
\mathcal G^{\Phi,\Psi}_{ab}(t)
=-\frac1{N^3Z_N}
 \operatorname{Tr}_{\rm physical}
 [T^{N-t-4}T_{\Psi_b}^{(4)}T^{t-4}T_{\Phi_a}^{(4)}].
\tag{6}
\]

Its minus sign is the original order of the two odd sources. Substituting
the adjoint and the original readouts \(\operatorname{tr}(C\mathcal G)\),
\(\operatorname{tr}(C\gamma_0\mathcal G)\) gives

\[
\begin{gathered}
\|[\chi]\|^2=\|\gamma_0[\chi]\|^2=1,\qquad
\langle[\chi],\gamma_0[\chi]\rangle=c_1/c_2,\\
s_2/c_2=\langle[\chi],[\partial_0^cS_0]\rangle,\qquad
s_1/c_2=\langle\gamma_0[\chi],[\partial_0^cS_0]\rangle,\\
\tau_2/c_2=\langle[\chi],[\partial_0^cT_0]\rangle,\qquad
\tau_1/c_2=\langle\gamma_0[\chi],[\partial_0^cT_0]\rangle.
\end{gathered}
\tag{7}
\]

Both readouts are used for every source target. The strict original
current theorem gives \(|c_1/c_2|<1\); the error theorem does not
replace it by a conditional sign.

## 3. One common signed tensor and its full Gram matrix

In the next formulas each tensor product has two independent copies of
the complete real Hilbert space in (4). An antisymmetric difference is
written out explicitly. It is a combination of two full ordered
products; it does not restrict the physical field space or the source.

Expanding (7) gives the two exact physical identities

\[
\begin{aligned}
\frac P{\widehat c_2^2}
={}&\frac12\left\langle
[\chi]\otimes\gamma_0[\chi]-\gamma_0[\chi]\otimes[\chi],\right.\\[-1mm]
&\hspace{22mm}\left.
[\partial_0^cS_0]\otimes[\partial_0^cT_0]
-[\partial_0^cT_0]\otimes[\partial_0^cS_0]\right\rangle,\\
\frac{\widehat\delta}{\widehat c_2^2}
={}&-\frac12\left\langle
[\chi]\otimes\gamma_0[\chi]-\gamma_0[\chi]\otimes[\chi],\right.\\[-1mm]
&\hspace{22mm}\left.
[\chi]\otimes[\partial_0^cT_0]-[\partial_0^cT_0]\otimes[\chi]
\right\rangle.
\end{aligned}
\tag{8}
\]

The same probe tensor occurs in both lines. A product of complete
traces in (8) has two independent gauge and thermal histories. Its
square has four; no same-history substitution is made.

For the matrix inequality below, the difference of the right and left
matrices is positive semidefinite. Define \(\mathcal K\) only as the
following displayed two-by-two Gram matrix of the two complete target
tensors, each divided by \(\sqrt2\):

\[
\mathcal K=
\begin{pmatrix}
\|[\partial_0^cS_0]\|^2\|[\partial_0^cT_0]\|^2
 -\langle[\partial_0^cS_0],[\partial_0^cT_0]\rangle^2
&-\dfrac{s_2}{c_2}\|[\partial_0^cT_0]\|^2
 +\dfrac{\tau_2}{c_2}
       \langle[\partial_0^cS_0],[\partial_0^cT_0]\rangle\\
-\dfrac{s_2}{c_2}\|[\partial_0^cT_0]\|^2
 +\dfrac{\tau_2}{c_2}
       \langle[\partial_0^cS_0],[\partial_0^cT_0]\rangle
&\|[\partial_0^cT_0]\|^2-\dfrac{\tau_2^2}{c_2^2}
\end{pmatrix}.
\tag{9}
\]

It is positive semidefinite by its construction; its off-diagonal
entry keeps its displayed sign. Cauchy–Schwarz applied simultaneously
to the two targets in (8) proves the actual physical joint bound

\[
\begin{pmatrix}P/\widehat c_2^2\\
\widehat\delta/\widehat c_2^2\end{pmatrix}
\begin{pmatrix}P/\widehat c_2^2&
\widehat\delta/\widehat c_2^2\end{pmatrix}
\preceq\left(1-\frac{c_1^2}{c_2^2}\right)\mathcal K.
\tag{10}
\]

All entries of (9) are original fully integrated source correlations.
For example, the diagonal current norm is exactly the original
two-source coefficient with both centered differences, divided by
\(c_2\). The two orientations of a mixed norm are retained by the
real pairing (4).

The electric-electric term cancels before any norm bound. Indeed,
the original identities
\(S_0=\gamma_0(\chi^B-\chi^E)\),
\(T_0=\gamma_0\chi^E\) give

\[
\begin{aligned}
&\|[\partial_0^cS_0]\|^2\|[\partial_0^cT_0]\|^2
-\langle[\partial_0^cS_0],[\partial_0^cT_0]\rangle^2\\
&\quad=
\|[\partial_0^c\chi^B]\|^2\|[\partial_0^c\chi^E]\|^2
-\langle[\partial_0^c\chi^B],[\partial_0^c\chi^E]\rangle^2.
\end{aligned}
\tag{11}
\]

Thus (8) retains the signed electric-magnetic tensor rather than
bounding two electric terms separately. The full strip Ward identity,
including the cubic \(B_0\), also gives

\[
[\partial_0^cS_0]+m[\chi]=-[B_0].
\tag{12}
\]

In the shared tensor for \(P-m\widehat\delta\), its first target
therefore becomes exactly \(-[B_0]\), with no omitted cubic or
source coefficient. At the scalar level this is the original
\(P-m\widehat\delta=\widehat b_1\widehat\tau_2-
\widehat b_2\widehat\tau_1\).

## 4. The approximate probe column and reality

The finite evaluation changes only the complete common odd probe near
time zero. Sew that complete polynomial into the same original coherent
strip and pad to boundaries \(-2,2\). Denote its four-output mark by
\(T_{\chi_a}^{(4),[L]}\). This notation means the finite evaluation of
the original source-bearing strip, including its fine scalar density;
it is not a new physical probe. The unmarked transfer operator outside
the strip stays the original \(T\).

The temporal support can be checked directly. Every changed fine
Gaussian coefficient uses slice one and its boundary fermions on
slices zero and two. Every plaquette containing a changed temporal
link or a time-one spatial link lies between slices zero and two.
The original \(\chi(0)\) clover additionally reaches slice minus one.
Thus the entire changed source-bearing density lies in \([-1,2]\).
One unchanged transfer step on the left pads it to \([-2,2]\).
The Schur series may extend in space, but never outside these temporal
boundaries. Its full boundary polynomial, all probe-link derivatives,
fine mass insertions, scalar Pfaffian and gauge-action contacts are
inside this same mark. No action term outside the mark is modified.

The asymmetric slice-one block need not give this approximate mark the
original coherent adjoint. Therefore define its **dual probe column**
by that adjoint explicitly:

\[
[\chi]_{a,\mathrm{dual}}^{[L]}
=\frac{T^{(t-4)/2}
 \sum_b(-C\gamma_0)_{ab}
              (T_{\chi_b}^{(4),[L]})^\dagger
 T^{(N-t-4)/2}}{\sqrt{N^3\widehat c_2}}.
\tag{13}
\]

For the exact mark, (13) is \([\chi]\). For the approximate mark,
substitution in the full ordered trace (6) gives, without an adjoint
assumption on that mark,

\[
\begin{aligned}
\widehat a_2^{[L]}/\widehat c_2
 &=\langle[\chi]_{\mathrm{dual}}^{[L]},[\Phi]\rangle,\\
\widehat a_1^{[L]}/\widehat c_2
 &=\langle\gamma_0[\chi]_{\mathrm{dual}}^{[L]},[\Phi]\rangle,
\end{aligned}
\quad
(a,\Phi)=(c,\chi),(s,\partial_0^cS_0),(\tau,\partial_0^cT_0).
\tag{14}
\]

The denominator of (13)–(14) is the **original** current integral.
No approximate vacuum partition is used.

The readouts in (14) are real for these finite evaluations. In the
pinned original Clifford frame the full-spinor matrix \(\gamma_1\gamma_3\)
has determinant one and satisfies

\[
(\gamma_1\gamma_3)\gamma_\mu^*(\gamma_1\gamma_3)^{-1}=\gamma_\mu,
\qquad
(\gamma_1\gamma_3)^TC(\gamma_1\gamma_3)=C,
\qquad [\gamma_1\gamma_3,\gamma_0]=0.
\tag{15}
\]

All adjoint transports and all clover color coefficients are real.
Consequently complex conjugation of the original integrand is its
full Berezin change of coordinates by \(\gamma_1\gamma_3\), on every
site and color. Its Jacobian is one. The two readout matrices are
preserved by (15). The finite spatial series has real coefficients
and preserves the same identities; its fine Pfaffian logarithm is
real on its fixed branch. This proves reality of all six finite raw
readouts. It does not use positivity of a signed retained source.

Set \(\kappa_L=\widehat c_2^{[L]}/\widehat c_2\), solely as a
computational normalization ratio. Equation (14) gives
\(\kappa_L=\langle[\chi]_{\mathrm{dual}}^{[L]},[\chi]\rangle\).
At the depth used below \(\kappa_L>1/2\). Its calibrated column
\([\chi]_{\mathrm{dual}}^{[L]}/\kappa_L\) gives all the finite
readouts normalized by their same \(\widehat c_2^{[L]}\).
A common constant multiplier of the entire probe cancels exactly.

## 5. The reflected second block and the cancellation in the squared error

The norm in (4) of the difference in (13) sews two marks. One is the
slice-one evaluation at the original probe. The other is its adjoint,
with the output transformation \(-C\gamma_0\), at the sink center
\(t\). The adjoint reflects the finite strip, so its fine slice is
\(t-1\). It does **not** replace the arc \(t-4\) by the arc
\(N-t-4\); those two distinct powers stay as displayed in (6).
The two output transformations square to the identity, and the
original odd-order sign remains the one in (6).

This reflection is compatible with the finite evaluation itself.
The original coherent reflection reverses the two temporal factors
and their Haar variables, carries the fine slice to the reflected
fine slice, and acts on the original odd source by
\(-C\gamma_0\). The fine matrix transforms by the inherited
charge/spin transpose-conjugation identity. Every retained power of
that matrix, the trace in the logarithmic series and its real scalar
coefficients obey the same identity. The Pfaffian branch starts at
the same positive scalar matrix. Changing which of the two temporal
links is used as the fine Haar variable after reflection is another
exact product-Haar change of variables. The complete fine Berezin
dimension is \(12N^3\), divisible by four; no additional orientation
sign is generated. Hence the reflected finite strip is exactly the
dual mark in (13), including every induced boundary coefficient.

The source-map and strip normalization used here are the inherited
canonical ones in `inputs/full_ward_defect_adjoint.md`, equations
(10)–(14) and (17)–(20). The latter also supplies (12), as an identity
of completely integrated strip operators, not a field equation used
to delete a point-split cubic term.

The two fine slices \(1,t-1\) and their boundary sets \(\{0,2\}\),
\(\{t-2,t\}\) are disjoint for every period in (1). The original
source gluinos at \(0,t\) are retained. Thus the squared norm is
the exact **mixed second difference**

\[
\|[\chi]_{\mathrm{dual}}^{[L]}\|^2
=\frac1{N^3\widehat c_2}\sum_a
\operatorname{Tr}_{\rm physical}
\left[T^{N-t-4}T_{\chi_a}^{(4),[L]}T^{t-4}
                    (T_{\chi_a}^{(4),[L]})^\dagger\right],
\tag{16a}
\]

and hence

\[
\begin{aligned}
\|[\chi]_{\mathrm{dual}}^{[L]}-[\chi]\|^2
=\frac1{\widehat c_2}\bigl(
\widehat c_2^{[L,L]}-\widehat c_2^{[L,0]}
-\widehat c_2^{[0,L]}+\widehat c_2^{[0,0]}\bigr).
\end{aligned}
\tag{16}
\]

The superscripts in (16) specify the two reflected local evaluations
just described; zero means the exact fine expression. In particular
\(\widehat c_2^{[0,0]}=\widehat c_2\), and the two single-block
cross terms are conjugates. By (15) they are the same real
\(\widehat c_2^{[L]}\).

The two blocks in (16) are in **one complete thermal history**, solely
to evaluate a positive norm. The separate two-copy tensor in (8) is
what represents the two independent histories of \(P\) and
\(\widehat\delta\). Neither construction factorizes the full gauge
integral. The reflected auxiliary block is not substituted into the
definition of either physical target.

For fixed original gauge fields, the union of the two fine blocks has
a block-diagonal fine matrix. Its temporal cross blocks have norm
one: their two boundary supports are disjoint. The retained matrix
and every straight interpolation considered below therefore still
have norm less than ten. All remaining gauge and Berezin integrations
are complete.

The following constants are precisely those proved in the companion
current-error theorem; they are defined here only for the estimate:

\[
q=\frac{7776}{10367},\qquad
M=576N^2 10^{6N^4},\qquad
h=N^{-3}e^{-2200N^4}\beta_N^{-64N^4},\qquad
\widehat c_2\ge h>0.
\tag{17}
\]

Each exact fine Pfaffian has modulus at most \(8^{6N^3}\). If
\(25N^3q^L\le1\), its finite change has modulus at most the exact
fine Pfaffian modulus times \(75N^3q^L\); a straight interpolation
of its value has modulus at most three times the exact one. Each
retained Schur change has norm at most \(2q^L\). These are bounds
on complete coefficients, not on a probabilistic conditional mean.

The complementary Pfaffian for the two-source retained integral in
(16) has polynomial degree
\(n=6(N-2)N^3-1\). For source rows of fixed norm, the first derivative
bound is \(n10^{n-1}\) times the perturbation norm, as in the companion
proof. The required mixed derivative obeys the explicit bound

\[
|D^2\operatorname{Pf}(A)[E_1,E_2]|
\le9n^2 10^{n-2}\|E_1\|\|E_2\|,
\qquad\|A\|\le10.
\tag{18}
\]

To derive (18), apply the two-variable Cauchy coefficient formula to
the polynomial at \(A+zE_1/\|E_1\|+wE_2/\|E_2\|\), with both
radii \(10/n\). Its modulus is bounded by
\(10^n(1+2/n)^n\), and \((1+2/n)^n<e^2<9\).
The two-source row factor multiplies the same bound. A zero perturbation
is immediate. This proof uses no inverse and includes every retained
kernel stratum.

Now write the integrand in (16) as the product of the two fine
Pfaffians and the full complementary retained Pfaffian. Interpolate
each fine Pfaffian value linearly and each of the two Schur corrections
linearly. The mixed second difference is the integral of its mixed
derivative over the unit square. Both single-block terms cancel before
the absolute value is taken. The four derivative contributions have
the following coefficients, after the common source/volume bound:

\[
\begin{array}{c|c}
\text{two fine Pfaffian derivatives}&5625N^6q^{2L}\\
\text{one fine Pfaffian and one retained derivative, both orders}
 &540N^7q^{2L}\\
\text{two retained derivatives}&\dfrac{2916}{25}N^8q^{2L}.
\end{array}
\tag{19}
\]

The last coefficient is \(3^2\cdot9\cdot(6N^4)^2\cdot4/100\).
The middle coefficient is
\(2\cdot75N^3\cdot3\cdot6N^4\cdot2/10\).
For \(N\ge36\),

\[
\frac{5625}{N^2}+\frac{540}{N}+\frac{2916}{25}
\le\frac{5625}{1296}+15+\frac{2916}{25}<144.
\tag{20}
\]

The two fine Pfaffians cost \(8^{12N^3}\), while the retained
Pfaffian has degree \(6(N-2)N^3-1\). With the original clover and
readout constants these are bounded by the same \(M\) in (17), not
by a new partition or a changed source. The original gauge weight is
between zero and one on the entire compact domain. Integrating every
remaining variable, (16)–(20) prove the quantitative shared estimate

\[
\boxed{
\|[\chi]_{\mathrm{dual}}^{[L]}-[\chi]\|^2
\le144N^8\frac Mh q^{2L}.}
\tag{21}
\]

The exponent \(2L\) is the cancellation gained by using the common
probe and the mixed second difference. Bounding the four terms in
(16) separately would leave a first-order tail instead.

## 6. A joint bound at the actual prescribed coupling

Calibration by the same current gives the exact norm identity

\[
\left\|\frac{[\chi]_{\mathrm{dual}}^{[L]}}{\kappa_L}-[\chi]\right\|^2
=\frac{
\|[\chi]_{\mathrm{dual}}^{[L]}-[\chi]\|^2-|\kappa_L-1|^2}
 {|\kappa_L|^2}.
\tag{22}
\]

This is subtraction of one known common normalization in a full
column difference; no physical mode or source output is removed.
In a convention with a complex inner product conjugate-linear in the
first entry, one divides by \(\overline{\kappa_L}\). Here (15)
proves that \(\kappa_L\) is real, so (22) is exactly the displayed
calibration. Denote the full norm on the left of (22) by \(\rho_L\).
Equations (21)–(22), for \(\kappa_L>1/2\), imply

\[
\rho_L\le24N^4\sqrt{M/h}\,q^L.
\tag{23}
\]

Use the companion explicit depth, for any nonnegative integer \(p\):

\[
L_N=\left\lceil5\left[
N^4(6700+192\log\beta_N)+(p+20)\log N\right]\right\rceil.
\tag{24}
\]

That theorem proves \(\kappa_{L_N}>1/2\), the tail hypothesis of
(21), and

\[
q^{L_N}\le\frac{N^{-p}}{768N^4(M/h)^3}.
\tag{25}
\]

Consequently

\[
\rho_{L_N}\le\frac{N^{-p}}{32(M/h)^{5/2}}.
\tag{26}
\]

For this next estimate every antisymmetric tensor difference is divided
by \(\sqrt2\). Expanding the difference of the calibrated probe
tensor and the exact probe tensor, its norm is bounded by
\(2\rho_L+\rho_L^2\). The division by \(\sqrt2\) is essential:
the corresponding bound for a raw tensor difference has an extra
factor \(\sqrt2\). With (26),

\[
\left\|
\frac{[\chi]_{\mathrm{dual}}^{[L_N]}\otimes
          \gamma_0[\chi]_{\mathrm{dual}}^{[L_N]}
 -\gamma_0[\chi]_{\mathrm{dual}}^{[L_N]}\otimes
          [\chi]_{\mathrm{dual}}^{[L_N]}}
 {\sqrt2\,\kappa_{L_N}^{\,2}}
-\frac{[\chi]\otimes\gamma_0[\chi]-
              \gamma_0[\chi]\otimes[\chi]}{\sqrt2}
\right\|
\le\frac{65N^{-p}}{1024(M/h)^{5/2}}.
\tag{27}
\]

The same fixed target Gram matrix (9) therefore gives a **correlated**
joint error enclosure. Let the two entries of the following column
be exactly the two displayed errors, with no separate mass or
determinant probe:

\[
\begin{aligned}
&\begin{pmatrix}
\dfrac{P^{[L_N]}}{(\widehat c_2^{[L_N]})^2}
 -\dfrac P{(Z_Nc_2)^2}\\[1mm]
\dfrac{\widehat\delta^{[L_N]}}{(\widehat c_2^{[L_N]})^2}
 -\dfrac{\widehat\delta}{(Z_Nc_2)^2}
\end{pmatrix}
\begin{pmatrix}
\dfrac{P^{[L_N]}}{(\widehat c_2^{[L_N]})^2}
 -\dfrac P{(Z_Nc_2)^2}&
\dfrac{\widehat\delta^{[L_N]}}{(\widehat c_2^{[L_N]})^2}
 -\dfrac{\widehat\delta}{(Z_Nc_2)^2}
\end{pmatrix}\\
&\hspace{18mm}\preceq
\frac{65^2N^{-2p}}{1024^2(M/h)^5}\,\mathcal K.
\end{aligned}
\tag{28}
\]

For an explicit bound on the target norms, each centered current in
(5) has the \(\chi\) coherent adjoint. Its squared norm is the
original \(\ell_2\) readout with that same centered current at both
ends, divided by \(c_2\), at the very same arc lengths \(t-4\),
\(N-t-4\). Spatial translation replaces one spatial sum by its
original point source with the exact factor \(1/N^3\). The point
centered-source row has norm at most twelve, and its spatially summed
row at most \(12N^{3/2}\). The full, unblocked two-row Pfaffian bound
with \(\|D_W\|<10\) therefore gives

\[
\|[\partial_0^cS_0]\|^2\le M/h,
\qquad \|[\partial_0^cT_0]\|^2\le M/h,
\qquad \operatorname{tr}\mathcal K\le(M/h)^2+M/h.
\tag{29}
\]

This establishes the column bounds from their actual reflected
source geometry; it does not infer them merely from the six original
scalar values. All auxiliary norm sources retain their complete
spinors and are used only to enclose the unchanged targets (2).

The same bound can be checked without translating a norm source to a
point. Both spatially summed centered rows have norm at most
\(12N^{3/2}\), so the complete two-row/readout factor is at most
\(576N^3\). The norm definition (5) divides this by exactly
\(N^3\widehat c_2\). The resulting upper bound
\(576\,10^{6N^4-1}/h\) is smaller than \(M/h\). For the equality
between the single-block coefficient in (16) and the original
point-probe readout, spatial translation is exact: the block is
performed at every spatial site, its matrix powers and traces are
translation covariant, and the original spatial spin structure is
periodic. Summing the translated probe over all \(N^3\) sites
therefore supplies precisely the factor \(N^3\), with no change
of its original readout or of either temporal arc. In the two-block
norm estimate (21) both marked sources are also spatially summed;
the same explicit \(N^3\) numerator factor cancels its original
\(N^3\widehat c_2\) denominator before the bound (17) is applied.

Since \(M/h\ge1\) and \(2\cdot65^2<128^2\), (28)–(29) imply
the concrete all-period, all-cap result

\[
\boxed{
\left[
\left|\frac{P^{[L_N]}}{(\widehat c_2^{[L_N]})^2}
          -\frac P{(Z_Nc_2)^2}\right|^2
+\left|\frac{\widehat\delta^{[L_N]}}
                    {(\widehat c_2^{[L_N]})^2}
          -\frac{\widehat\delta}{(Z_Nc_2)^2}\right|^2
\right]^{1/2}
\le\frac18N^{-p}.}
\tag{30}
\]

This is a quantitative common-source error bound at the prescribed
coupling. The original signed Pfaffian and every remaining gauge
integration are present. Retained kernel strata and negative bare
masses are covered by the polynomial proof.

## 7. Scope: accuracy does not determine a signed center

The signed off-diagonal term of (9) remains. Its positivity as part
of a Gram matrix supplies no orientation: (10) is invariant under
simultaneous sign reversal of its two left entries and always admits
the origin. It does not exclude a zero of the determinant. The exact
electric-electric cancellation (11) leaves the complete electric-
magnetic comparison unevaluated.

The finite centers in (30) still contain all original gauge integrals.
Neither their signs nor a determinant margin at any admissible mass
has been calculated here. The theorem controls how accurately that
same center can be evaluated in the fine fermionic block; it does not
set the center to zero. In particular, it does not prove

\[
\widehat\delta_N(m_N)\ne0,\qquad
N\left|P_N(m_N)/\widehat\delta_N(m_N)\right|\longrightarrow0.
\tag{31}
\]

The block and finite expressions retain their complete mass and gauge
responses. Their finite series must be differentiated in order,
including the finite derivative boundary terms. The exact original
law retains \(-\langle O\Sigma\rangle+\langle O\rangle\langle\Sigma\rangle\)
and the full coupling response; finite derivatives use the complete
differentiated finite weight. A value estimate such as (30) is not
silently promoted to a derivative estimate.

No scoring ledger is changed. The new result is an actual uniform
joint numerical-error theorem and its physical signed Gram enclosure.
The required tuned-family or endpoint-sign theorem remains open.

## 8. Exact checks

`verify_shared_signed_current_error.py` records five scientific method
groups and one separate provenance group. The finite operator check
uses every one of four spinor outputs on a complete four-state
auxiliary Hilbert space, with the actual unequal powers \(8,20\).
Its approximate mark is deliberately not self-dual. It checks both
original readout signs, the reflected trace (16a), the two mixed
terms, both shared signed tensor outputs and the \(\sqrt2\)
normalization. An unreflected mark and an arc swap are detected.
The retained-Pfaffian polynomial check confirms that the full mixed
difference has two error factors and remains valid at a vacuum kernel.
The signed-functional check distinguishes two independent histories
from a same-history product and distinguishes a constant common
factor from a field-dependent one. All comparisons use exact rational
or symbolic arithmetic. These fixtures do not evaluate the original
physical gauge integral. The complete receipt is
`shared_signed_current_error_certificate.json`.
