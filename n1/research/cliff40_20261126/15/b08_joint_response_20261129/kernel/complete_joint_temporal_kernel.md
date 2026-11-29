# Complete two-source temporal kernel and signed covariance enclosure

29 November 2026 UTC. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/joint_kernel_34`.
Issue 149, cliff40-15. Immutable input: PR 215,
`3734fd7bf60dbc9dc1726117697a5f45b7d5882e`, tree
`5c81c9901a8c01cd089e402efe9a649f49f95eae`.

**Result.** The complete two-source reconstruction has the explicit
positive convolution density in (10), with mass `1/9`. Its joint
source/time kernel is positive in the matrix quadratic-form sense.
Equations (12) and (17) enclose a reconstructed heterogeneous pairing
around its actual signed unfiltered pairing, using the same complete
separated-current normalization. They do not evaluate that center or
show that the radius is small. No physical endpoint sign, determinant
exclusion, regular tuned mass, asymptotic family, or score increment is
claimed.

## 1. Original complete columns, including unequal thermal arcs

Retain the original SU(2) Wilson action, complete oriented Majorana
Pfaffian, joint Berezin source coefficient, every cubic source and
contact, original spinor output `a`, and complete physical trace.
The unchanged domain is

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
|m|\le\frac1{2592},\qquad
g_N^2=\frac1{\log N},\qquad\beta_N=4\log N.
\tag{1}
\]

The inherited full source theorem and strict current theorem give a
positive injective transfer and

\[
\sum_a\left\|
T^{(t-2)/2}T_{\chi_a}^{(2)}T^{(N-t-2)/2}
\right\|_2^2=N^3Z_Nc_2(t)>0.
\tag{2}
\]

Use the inherited complete column notation
\([\Phi]_{t,\chi}\) and underlying real Hilbert pairing of [2,3].
It sums the entire original spinor output and complete operator norm;
it retains both real and imaginary coordinates. Source labels
\(\Phi,\Psi\) denote complete marked source coefficients, including
heterogeneous choices. No equality of the two sources is assumed.

There is a simultaneous fixed-parameter half-power representative for
all even-width marks used below. To justify this also for odd admitted
periods, [3, equations (11)--(12)] gives

\[
T^{[2k]}=T^k,\qquad
T^{[2k+1]}=T^kM_gK^{1/2},\qquad T=M_gKM_g.
\tag{3}
\]

The left polar decomposition of \(M_gK^{1/2}\) has positive factor
\(T^{1/2}\). Its other factor is unitary: the original positive
densities and every Wilson convolution coefficient are injective,
and both this product and its adjoint have dense range. The same
unitary consequently occurs for every odd integer in (3); even
integers have the identity factor. The widths two, four and eight
are even. Thus the parities of both complementary thermal arcs are
unchanged when a source is padded, and all its left and right unitary
factors are common to every source. They commute with the gauge
action. Applying this common pair of unitaries to all columns
preserves every complete physical pairing.

In that common representative, pad the width-two mark by three
ordinary transfer factors on each side, or the width-four mark by
two on each side. Every column needed for the reconstruction then has
the form

\[
[\Phi]_{t,\chi,a}
=\frac{T^{(t-8)/2}T_{\Phi_a}^{(8)}T^{(N-t-8)/2}}
       {\sqrt{N^3Z_Nc_2(t)}},
\qquad
\langle[\Phi],[\Psi]\rangle
=\operatorname{Re}\sum_a\operatorname{Tr}_{\rm physical}
       ([\Phi]_a^\dagger[\Psi]_a).
\tag{4}
\]

The subscript on brackets in later formulas is the same `t,chi`.
In particular \(\|[\chi]\|^2=1\). No parameter derivative of the
unitary conversion is asserted; the differentiable integer factors
of [3] remain the factors used for connected responses.

For the actual `N=36,t=12`, the half powers in (4) are `2,8`, and
the two unweighted thermal arcs are `4,16`. At every period in (1)
they are positive. The original full trace and all source-strip
coefficients are retained. Imaginary powers of the injective transfer
are unitaries and preserve the physical space.

## 2. The joint source/time kernel

For real modular times \(s,u\), direct multiplication of the full
columns in (4), followed by one cyclic permutation in the complete
trace, gives

\[
\begin{aligned}
&\langle T^{is}[\Phi]T^{-is},T^{iu}[\Psi]T^{-iu}\rangle\\
&=\frac1{N^3Z_Nc_2(t)}\operatorname{Re}\sum_a
 \operatorname{Tr}_{\rm physical}\!\left[
 T^{N-t-8}(T_{\Phi_a}^{(8)})^\dagger
 T^{t-8+i(u-s)}T_{\Psi_a}^{(8)}T^{-i(u-s)}\right].
\end{aligned}
\tag{5}
\]

For any finite list of complete source labels and times, and any real
coefficients, the corresponding matrix quadratic form is the squared
norm of the same full linear combination of
\(T^{is}[\Phi]T^{-is}\). It is nonnegative. This proves the joint
kernel's positive-definiteness, without a sign assertion for any
individual heterogeneous entry in (5). The unequal arcs, original
source order and every spinor output are unchanged in that proof.

The inherited exact reconstruction [1] is

\[
\int_{\mathbb R}
 \frac{\sqrt3\,ds}{12[\cosh(\pi s/3)+1/2]}
 T^{is}[\Phi]T^{-is}.
\tag{6}
\]

For weighted Hilbert--Schmidt columns this is a Bochner integral:
the unitary conjugation is strongly continuous and its scalar density
has total mass `1/3`. For a general bounded complete strip it is a
weak-operator integral. No norm continuity on all bounded operators
is presumed. The inherited scalar calculation is

\[
\int_{\mathbb R}
 \frac{\sqrt3 e^{isE}\,ds}{12[\cosh(\pi s/3)+1/2]}
=\frac1{3+4\sinh^2 E}.
\tag{7}
\]

Here \(E\) is a logarithmic ratio of the two positive transfer
spectral values. It is only the scalar variable in the complete
left/right functional calculus; no spectral sector or physical state
is deleted. Thus (6) is selfadjoint and positive on the complete real
Hilbert space, bounded above by one third of the identity.

Pairing two separately reconstructed sources uses both modular times:

\[
\begin{aligned}
&\left\langle
 \int_{\mathbb R}\frac{\sqrt3\,ds}{12[\cosh(\pi s/3)+1/2]}
     T^{is}[\Phi]T^{-is},
 \int_{\mathbb R}\frac{\sqrt3\,du}{12[\cosh(\pi u/3)+1/2]}
     T^{iu}[\Psi]T^{-iu}\right\rangle\\
&=\int_{\mathbb R^2}
 \frac{3\,ds\,du}
 {144[\cosh(\pi s/3)+1/2][\cosh(\pi u/3)+1/2]}
 \langle T^{is}[\Phi]T^{-is},T^{iu}[\Psi]T^{-iu}\rangle.
\end{aligned}
\tag{8}
\]

The absolute value of the pairing is bounded by
\(\|[\Phi]\|\|[\Psi]\|\), and the scalar product measure has mass
`1/9`. Fubini's theorem therefore applies to the entire complete
trace, not a finite-state approximation. The next calculation
evaluates the convolution in (8).

## 3. Exact positive two-source density

Convolve the two even densities in (6). Changing the inner integration
variable to \(u=\exp(\pi v/3)>0\) gives, for \(s\ne0\),

\[
\begin{aligned}
&\int_{\mathbb R}
 \frac{3\,dv}
 {144[\cosh(\pi v/3)+1/2]
       [\cosh(\pi(s-v)/3)+1/2]}\\
&=\frac{e^{\pi s/3}}{4\pi}
 \int_0^\infty
 \frac{u\,du}
 {(u^2+u+1)(u^2+e^{\pi s/3}u+e^{2\pi s/3})}\\
&=\frac{e^{\pi s/3}}{4\pi(e^{\pi s}-1)}
 \left[(e^{\pi s/3}+1)\frac{\pi s}{3}
       -\frac{2\pi(e^{\pi s/3}-1)}{3\sqrt3}\right]\\
&=\frac{s\cosh(\pi s/6)/12-\sinh(\pi s/6)/(6\sqrt3)}
         {\sinh(\pi s/2)}.
\end{aligned}
\tag{9}
\]

Here is the full rational integration used in the third line. The
integrand on the second line equals

\[
\begin{aligned}
\frac1{e^{\pi s}-1}\Bigg\{
&\frac{e^{\pi s/3}+1}{2}
 \left[\frac{2u+1}{u^2+u+1}
       -\frac{2u+e^{\pi s/3}}
                    {u^2+e^{\pi s/3}u+e^{2\pi s/3}}\right]\\
&-\frac{e^{\pi s/3}-1}{2}
 \left[\frac1{u^2+u+1}
       +\frac{e^{\pi s/3}}
                    {u^2+e^{\pi s/3}u+e^{2\pi s/3}}\right]
\Bigg\}.
\end{aligned}
\]

The first square bracket is the derivative of the logarithm of the
ratio of its two quadratics. Its integral from zero to infinity is
\(2\pi s/3\). Each term in the second square bracket integrates to
\(2\pi/(3\sqrt3)\): completing the square gives
\(2[\pi/2-\pi/6]/\sqrt3\), and the second term is the first after
scaling its positive integration variable. This proves every
coefficient in (9), including the sign of its second numerator term.

At zero the original positive integral is

\[
\frac1{4\pi}\int_0^\infty
 \frac{u\,du}{(u^2+u+1)^2}
=\frac1{4\pi}\left(\frac23-\frac{2\pi}{9\sqrt3}\right)
=\frac1{6\pi}-\frac1{18\sqrt3}.
\tag{9a}
\]

Continuity follows either by dominated convergence in the convolution
or by the limit of the last line of (9). Positivity and evenness
follow from the first line. Its mass is exactly the product
\((1/3)(1/3)=1/9\); its Fourier multiplier is
\(1/(3+4\sinh^2 E)^2\). Hence (8) becomes the explicit identity

\[
\boxed{\begin{aligned}
&\left\langle
 \int_{\mathbb R}\frac{\sqrt3\,ds}{12[\cosh(\pi s/3)+1/2]}
     T^{is}[\Phi]T^{-is},
 \int_{\mathbb R}\frac{\sqrt3\,du}{12[\cosh(\pi u/3)+1/2]}
     T^{iu}[\Psi]T^{-iu}\right\rangle\\
&=\int_{\mathbb R}
 \frac{s\cosh(\pi s/6)/12-\sinh(\pi s/6)/(6\sqrt3)}
      {\sinh(\pi s/2)}
 \langle[\Phi],T^{is}[\Psi]T^{-is}\rangle\,ds.
\end{aligned}}
\tag{10}
\]

Every appearance of the density in (10) uses its value (9a) at zero.
This is the one-trace, two-source response. A product of two separately
integrated original amplitudes instead contains two independent
physical histories and the multiplier

\[
\frac1{[3+4\sinh^2E][3+4\sinh^2E']}.
\tag{11}
\]

The two histories in (11) are not identified. Equations (10) and (11)
serve different roles in the adjacent physical Ward numerator proof.

## 4. A centered enclosure retaining the actual mixed sign

Suppose \(\|[\Phi]\|^2>0\). The three complete columns
\([\Phi]\), its reconstruction (6), and \([\Psi]\) have a
nonnegative Gram determinant. All entries are real under (4).
Expand that determinant, using selfadjointness of (6) and (10) for
its reconstructed squared norm. After collecting the mixed term,
the result is

\[
\boxed{\begin{aligned}
&\left|
 \int_{\mathbb R}\frac{\sqrt3\,ds}{12[\cosh(\pi s/3)+1/2]}
       \langle[\Phi],T^{is}[\Psi]T^{-is}\rangle
 -\frac{\displaystyle
   \int_{\mathbb R}\frac{\sqrt3\,ds}{12[\cosh(\pi s/3)+1/2]}
       \langle[\Phi],T^{is}[\Phi]T^{-is}\rangle}
       {\|[\Phi]\|^2}\langle[\Phi],[\Psi]\rangle
 \right|^2\\
&\le\Bigg[
 \int_{\mathbb R}
 \frac{s\cosh(\pi s/6)/12-\sinh(\pi s/6)/(6\sqrt3)}
      {\sinh(\pi s/2)}
       \langle[\Phi],T^{is}[\Phi]T^{-is}\rangle\,ds\\
&\hspace{10mm}
 -\frac{\displaystyle
   \left(\int_{\mathbb R}\frac{\sqrt3\,ds}{12[\cosh(\pi s/3)+1/2]}
       \langle[\Phi],T^{is}[\Phi]T^{-is}\rangle\right)^2}
       {\|[\Phi]\|^2}
 \Bigg]
 \left[\|[\Psi]\|^2-
       \frac{\langle[\Phi],[\Psi]\rangle^2}{\|[\Phi]\|^2}\right].
\end{aligned}}
\tag{12}
\]

For completeness the determinant expansion has six permutation terms: the
product of the three diagonal entries, twice the product of the
three off-diagonal entries, and the three negative products of one
diagonal entry with the square of its opposite off-diagonal entry.
Dividing by the first diagonal entry and completing the displayed
square gives (12). This calculation uses positivity of complete
column combinations and does not change any physical source or
trace.

Both square brackets on its right are nonnegative by the corresponding
two-column Gram determinants. The multiplier bound in (7) further gives

\[
\begin{aligned}
0\le{}&
 \int_{\mathbb R}
 \frac{s\cosh(\pi s/6)/12-\sinh(\pi s/6)/(6\sqrt3)}
      {\sinh(\pi s/2)}
       \langle[\Phi],T^{is}[\Phi]T^{-is}\rangle\,ds\\
&-\frac{\displaystyle
   \left(\int_{\mathbb R}\frac{\sqrt3\,ds}{12[\cosh(\pi s/3)+1/2]}
       \langle[\Phi],T^{is}[\Phi]T^{-is}\rangle\right)^2}
       {\|[\Phi]\|^2}\\
\le{}&
 \frac13\int_{\mathbb R}\frac{\sqrt3\,ds}{12[\cosh(\pi s/3)+1/2]}
       \langle[\Phi],T^{is}[\Phi]T^{-is}\rangle\\
&-\frac{\displaystyle
   \left(\int_{\mathbb R}\frac{\sqrt3\,ds}{12[\cosh(\pi s/3)+1/2]}
       \langle[\Phi],T^{is}[\Phi]T^{-is}\rangle\right)^2}
       {\|[\Phi]\|^2}.
\end{aligned}
\tag{13}
\]

Equation (12) is the signed-center covariance enclosure. Applying it
to the original current sets \(\|[\Phi]\|^2=1\), so its center is
the actual signed \(\langle[\chi],[\Psi]\rangle\) times the actual
first current moment. The second moment is the full two-source
quantity (10), not a replacement by the first moment.

In particular the inherited strict bound

\[
0<\int_{\mathbb R}\frac{\sqrt3\,ds}{12[\cosh(\pi s/3)+1/2]}
       \langle[\chi],T^{is}[\chi]T^{-is}\rangle<\frac13
\tag{14}
\]

does not make the first bracket in (12) strictly positive. Its
multiplier is even. A complete source with one nonzero absolute
logarithmic transfer ratio has constant multiplier and zero variance
while still failing to commute with the transfer. The auxiliary
check records this exact case. No division by this variance is used.

The original \(\gamma_0\) commutes with the modular conjugation and
preserves the full spinor norm. It does not follow that its mixed
moment equals \(c_1/c_2\) times the ordinary moment. Every use of the
complete determinant probe must retain both

\[
\langle[\chi],T^{is}[\chi]T^{-is}\rangle,
\qquad
\langle[\chi],\gamma_0T^{is}[\chi]T^{-is}\rangle.
\tag{15}
\]

The adjacent physical specialization expands these moments for the
actual probe and for two independent numerator histories.

## 5. A second enclosure centered at one third of the full mixed entry

The exact positive scalar complement is

\[
\frac13-\frac1{3+4\sinh^2E}
=\frac{4\sinh^2E}{3(3+4\sinh^2E)}\ge0.
\tag{16}
\]

Apply the two-column Gram determinant to this positive complete
functional calculus. With all source terms retained, it gives

\[
\boxed{\begin{aligned}
&\left|\frac13\langle[\Phi],[\Psi]\rangle
 -\int_{\mathbb R}\frac{\sqrt3\,ds}{12[\cosh(\pi s/3)+1/2]}
       \langle[\Phi],T^{is}[\Psi]T^{-is}\rangle\right|^2\\
&\le
 \left[\frac13\|[\Phi]\|^2
 -\int_{\mathbb R}\frac{\sqrt3\,ds}{12[\cosh(\pi s/3)+1/2]}
       \langle[\Phi],T^{is}[\Phi]T^{-is}\rangle\right]\\
&\quad\cdot
 \left[\frac13\|[\Psi]\|^2
 -\int_{\mathbb R}\frac{\sqrt3\,ds}{12[\cosh(\pi s/3)+1/2]}
       \langle[\Psi],T^{is}[\Psi]T^{-is}\rangle\right].
\end{aligned}}
\tag{17}
\]

This second interval also retains the signed heterogeneous entry in
its center. Its positivity alone gives no sign of the reconstructed
mixed response. For a current column its first deficit has the
inherited exact upper bound

\[
0<\frac13-
 \int_{\mathbb R}\frac{\sqrt3\,ds}{12[\cosh(\pi s/3)+1/2]}
       \langle[\chi],T^{is}[\chi]T^{-is}\rangle
\le\frac{c_2(t-2)+c_2(t+2)-2c_2(t)}{9c_2(t)}.
\tag{18}
\]

Neither this current ratio nor the heterogeneous deficit is bounded
here by a quantity tending to zero. A full-source error small relative
to the original separated-current signal remains an additional
physical estimate, not a consequence of (17).

## 6. Complete responses and acceptance boundary

Every identity above holds at each actual mass and coupling in (1),
with the complete interacting transfer, complete marked coefficients
and complete normalization at those same parameters. In particular
the two-source source map is the original joint coefficient before
any sources are set to zero. It includes all source-order signs,
two-, four- and six-gluino terms when two defect sources are present,
and all coincident strip contacts. The full Pfaffian is neither
divided out at a fixed gauge field nor replaced by its absolute value.

The differentiated connected mass and gauge responses contain the
derivative of each marked source, every ordered transfer insertion,
the differentiated cubic coefficient, and the normalization
subtraction. They are the complete responses in [3,4]. A positive
fixed-parameter Gram does not make its derivative positive. No source,
transfer factor or normalization is frozen in a response claim here.

The physical fine readout reconstructed by (6) is identically its
original integrated raw source function. PR 211's coefficientwise
mass enclosures [5] apply to those declared raw readouts, numerator
and determinant as regularity input. They do not provide the actual
mixed central values. Nor do their explicit constants automatically
apply to the individual nonlocal modular moments in (12)--(18).
No termwise derivative estimate for those moments is asserted.

The physical specialization retains the complete electric derivative
in the determinant and the complete two-history antisymmetric source
in the Ward numerator. The required endpoint or residual argument
would have to evaluate the actual signed centers and establish
radii that exclude zero for the determinant and give the required
Ward signs or small regular residual along all admitted `N`.
Those bounds are not supplied by the scalar kernel calculation.

The accepted score therefore remains `1011/25=40.44`. The requested
`40.45` is not established. No ledger or criterion is changed.

## 7. Exact method checks and immutable sources

`verify_joint_temporal_kernel.py` is a read-only exact verifier. Its
auxiliary transfer systems retain all six canonical modes, every
Fock state, all original coherent spinor-output positions, full
linear/cubic source contacts and both unequal thermal arcs. These
finite systems test algebra and normalization; they are not SU(2)
Wilson gauge integrals or evidence for an asymptotic family. The
analytic full-trace result is proved in (5)--(18).

The convolution identity, complete joint source/time Gram, distinction
between one and two reconstructions, signed centered and complement
enclosures, nonfactorizing mixed spinor moments, exact sharpness and
zero-variance case are checked separately from source provenance.
The source registry pins the following exact bytes in the PR 215 tree:

1. [Complete temporal reconstruction](inputs/complete_temporal_source_reconstruction.md),
   Git blob `c51a4275d6e4d6c0ab545a66a05e781a976a89e5`.
2. [Complete longitudinal mass Gram](inputs/complete_longitudinal_mass_gram.md),
   Git blob `544f2c8aa1a995a28ba4f6ff73e38355e765e1bf`.
3. [Physical connected first response](inputs/physical_connected_first_response.md),
   Git blob `a07c2584044b5cae288cbcd79a0fce237f5bdcc1`.
4. [Full Ward-defect adjoint](inputs/full_ward_defect_adjoint.md),
   Git blob `fe4608211f6a5f446ec334451e326bb1cb7d63e3`.
5. [Coefficientwise mass enclosures](inputs/raw_polynomial_mass_enclosures.md),
   Git blob `4e4fb9840a6fc44de8fde75dd6e794068e6aa700`.
6. [Inherited spinor and coherent-adjoint verifier](inputs/physical_wronskian_verifier.py),
   Git blob `db0d0723ea1ce1f5a73b154def03da2fd6b5f2e5`.

The inherited one-source reconstruction, ordinary defect Gram and
two-history longitudinal Gram are not counted as new results. No
PR 216 packet is an input, and all prior packets remain read-only.
