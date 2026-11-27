# The complete Wilson Ward identity with an integer vacuum angle

27 November 2026, America/Los_Angeles.
Author: ChatGPT, GPT-6 Astra Pro, /root. Human operator: Li Botao.
Input: PR166 at 441e3e58991506885146b25f1708432528c0c093.
This is a finite-regulator theorem and a scope correction. It does not
establish a critical mass, a continuum theta theory or a score increment.

## 1. Original action, sources and the additional gauge observable

Use the complete action, oriented Majorana measure, spinor conventions,
periodic gauge links and antiperiodic temporal Majorana field in
[the original current identity](sources/current_and_ward.md).
In particular, the existing notation is

\[
 S_{\rm total}=\frac{S_W}{g^2}
       +\frac12\lambda^T C D_W(m)\lambda,\qquad \beta=\frac4{g^2}.
\]

The companion theta construction specifies the bounded real integer
gauge observable \(Q(U)\) on the whole compact link space. It uses
sixteen fundamental Wilson diagnostic kernels, one for every periodic
or antiperiodic choice of their four probe boundary signs, and the
stated odd integer rule on their ordered indices. These diagnostic
matrices are not physical fermions. They do not replace \(D_W(m)\),
alter its spin structure, or remove any of its source coefficients.
On their singular sets the companion gives an explicit integer value.

The defining extra weight is exactly \(e^{i\theta Q(U)}\). The source
integral is

\[
 Z_\theta\langle O\rangle_\theta
  =\int dU\,d_C\lambda\,
       e^{i\theta Q(U)}e^{-S_{\rm total}}O(U,\lambda).
 \tag{1}
\]

Here \(O\) is any finite ordered polynomial in the original Majorana
fields with smooth gauge coefficients; \(Z_\theta\) is the same integral
with \(O=1\). The unnormalized statements below hold for every complex
theta. Normalized statements are used only where \(Z_\theta\ne0\);
the companion response theorem supplies explicit such domains.
Every physical Pfaffian minor, including a saturated coefficient on a
physical kernel stratum, remains in (1).

The original odd derivation \(Q_\xi\), its link tangent \(v_{e}^{a}\),
and the original complete defect \(B\) are exactly those of
sections5–7 of the pinned current identity. Its four-component spinor
parameter is periodic in space and antiperiodic in time. Its measure
divergence is zero, and its action variation is

\[
 Q_\xi S_{\rm total}
 =\frac1g\sum_x\xi_x^T C
       \left[\sum_\mu\partial_\mu^c S_\mu+B\right](x).
 \tag{2}
\]

The complete cubic part, all clovers, all contacts and the thermal
seam in that source identity are retained. Equation(2) concerns the
original smooth action. No derivative of the theta weight has yet
been taken.

## 2. Distributional differentiation is the required operation

For the existing left Haar derivative \(X_{e,a}\), define the derivative
of the bounded theta weight by its action on any smooth test function:

\[
 \int dU\,
      \left(X_{e,a}e^{i\theta Q}\right)O(U)
  =-\int dU\, e^{i\theta Q(U)}X_{e,a}O(U).
 \tag{3}
\]

Equation(3) is a distributional derivative: it is a continuous linear
functional on smooth tests, rather than an ordinary function on the
links. The original Haar field has zero divergence. The formula applies
coefficient by coefficient to the finite Grassmann polynomials used
below. Multiplication by their smooth coefficients is defined before
the ordinary finite Berezin integral.

Every diagnostic index, and consequently \(Q\), is constant in a
neighborhood of a configuration at which all sixteen diagnostic
kernels are invertible. Thus the distribution in(3) is supported in
the union of their zero-determinant sets. The companion proves that
this union has Haar measure zero. That fact does not make (3) zero.
The derivative of a discontinuous function can be supported on a
set of zero volume.

For example, in a regular crossing patch let a hypersurface separate
constant charges \(q_-\) and \(q_+\), with its unit normal pointing from
the minus side to the plus side. Use a product bi-invariant metric
and normalize its volume to the original probability Haar measure.
Let \(n_{e,a}\) be the metric pairing of this unit normal with the
existing Haar vector field. The symbol \(\delta_{\rm surface}\)
means integration with its induced surface measure, divided by the
same volume-normalization constant. Direct integration by parts on
the two sides gives

\[
 X_{e,a}e^{i\theta Q}
  =\left(e^{i\theta q_+}-e^{i\theta q_-}\right)
        n_{e,a}\,\delta_{\rm surface}.
 \tag{4}
\]

This is a local formula on that regular patch. At intersections and
degenerate diagnostic crossings the full definition(3) remains in
force; no unproved assertion about their codimension or flux is used.
In particular the ambiguous expression
\(i\theta e^{i\theta Q}X_{e,a}Q\) is not substituted for (4).
The value of a discontinuous multiplier on the surface would not
supply the finite jump in(4).

Since \(|Q|\le4N^4\), the function \(e^{i\theta Q}\) is entire in
theta as a bounded function at each finite lattice. Thus (3) is an
entire distribution and, for every nonnegative integer \(k\),

\[
 \partial_\theta^k X_{e,a}e^{i\theta Q}
   =X_{e,a}\!\left[(iQ)^k e^{i\theta Q}\right].
 \tag{5}
\]

This identity retains the distribution at every theta order.

## 3. Full supersymmetry identity

Because the theta weight has no Majorana dependence, its variation is

\[
 Q_\xi e^{i\theta Q}
   =\sum_{e,a}v_e^a X_{e,a}e^{i\theta Q}.
 \tag{6}
\]

The order in(6) is fixed: the odd link tangent is on the left.
The vanishing divergence of the original Haar/Berezin derivation
implies the following identity of distributional integrals:

\[
 0=\int dU\,d_C\lambda\,
       Q_\xi\!\left(e^{i\theta Q}e^{-S_{\rm total}}O\right).
 \tag{7}
\]

One can justify(7) directly using(3) and the original
\(\sum_{e,a}X_{e,a}v_e^a=0\), followed by Berezin integration.
Equivalently, approximate the bounded theta weight in the distribution
sense by smooth gauge functions, apply the original finite identity,
and pass to the distributional limit. Every test coefficient is smooth
on a compact space; no inverse of a physical or diagnostic kernel is
involved.

Expanding(7), with the original graded order preserved, gives

\[
\boxed{
 \langle Q_\xi O\rangle_\theta
  =\langle(Q_\xi S_{\rm total})O\rangle_\theta
   -\frac1{Z_\theta}
    \int dU\,d_C\lambda\, e^{-S_{\rm total}}
       \left[\sum_{e,a}v_e^a X_{e,a}e^{i\theta Q}\right]O .
}
\tag{8}
\]

Substituting(2) and performing the original antiperiodic central
summation by parts gives the complete current equation

\[
\boxed{
\begin{aligned}
 -\sum_{x,\mu}(\partial_\mu^c\xi_x)^T C
                       \langle S_\mu(x)O\rangle_\theta
 ={}&g\langle Q_\xi O\rangle_\theta
       -\sum_x\xi_x^T C\langle B(x)O\rangle_\theta\\
 &+\frac g{Z_\theta}\int dU\,d_C\lambda\,e^{-S_{\rm total}}
       \left[\sum_{e,a}v_e^a X_{e,a}e^{i\theta Q}\right]O .
\end{aligned}}
\tag{9}
\]

The first term on the right differentiates every source row, gauge
coefficient and ordered contact. The second contains the complete
original Wilson defect. The third is the additional topological
boundary functional. These are three separate terms of the exact same
original integral.

On a regular surface in(4), the last term is precisely

\[
 \frac g{Z_\theta}
   \left(e^{i\theta q_+}-e^{i\theta q_-}\right)
   \int_{\rm surface}d\sigma\,d_C\lambda\,
      e^{-S_{\rm total}}
      \left[\sum_{e,a}v_e^a n_{e,a}\right]O .
 \tag{10}
\]

At theta=0, or any integer multiple of \(2\pi\), the full derivative
of the weight is zero and(9) is exactly the published identity.
Within a smooth continuum topological sector the charge is constant
and there is likewise no local contribution. These statements do not
prove that the full fluctuating finite-lattice surface functional
vanishes for general theta.

The original physical \(D_W(m)\) and the fundamental diagnostic
kernels are different matrices. A zero of a diagnostic determinant
is not a demonstrated physical Majorana zero. Physical source
saturation therefore supplies no general reason to delete(10).

## 4. Consequence for original B08 readouts

The original current pairings and the original Ward quotient can
still be defined using(1) wherever their denominators are nonzero.
Their geometric spinor identities and source ordering are unchanged.
However, the theta=0 relation

\[
 s_i+b_i+mc_i=0
\]

cannot simply be reused at nonzero theta. Applying its original
separated-source test to(9) leaves the corresponding two scalar
readouts of the final integral in(9). An ordinary separated contact
can vanish while this charge-boundary term remains.

Likewise the old four-step strip operator identity was derived using
the smooth original weight before its positive-transfer
identification. A global theta weight need not factor into those
four-step kernels. No such factorization or positive transfer is
asserted here. The old Wronskian and determinant inequalities retain
their theta=0 hypotheses.

The complete theta-dependent determinant transport theorem in the
companion scope note uses two independent complete gauge histories.
It needs a supplied original absolute determinant anchor; (9) does
not create that anchor. The new boundary term is an additional
physical supplier to control in a theta-dependent mass prescription.

## 5. Exact elementary check of the omitted-boundary error

This is an auxiliary analytic example, not a Wilson configuration.
On a circle represented by \(-\pi<x<\pi\), assign charge zero for
negative \(x\) and charge one for positive \(x\), with arbitrary
values at the two endpoints. For the smooth test \(\cos x\),

\[
\begin{aligned}
 \int_{-\pi}^{\pi}e^{i\theta Q(x)}
          \frac{d}{dx}\cos x\,dx
 &=\int_{-\pi}^{0}(-\sin x)\,dx
       +e^{i\theta}\int_0^\pi(-\sin x)\,dx\\
 &=2-2e^{i\theta},\\
 \int_{-\pi}^{\pi}
       \frac{d}{dx}e^{i\theta Q(x)}\cos x\,dx
 &=(e^{i\theta}-1)\,[\cos0-\cos\pi]\\
 &=2e^{i\theta}-2.
\end{aligned}
\tag{11}
\]

Their sum is exactly zero. The ordinary charge derivative is zero
almost everywhere, but deleting the second line violates integration
by parts unless \(e^{i\theta}=1\). Both the crossing at zero and the
circle seam are included. No numerical or finite-matrix test is
needed for this fully evaluated identity.

## 6. Axial rotations keep the existing Wilson breaking

The exact finite axial identity is already proved in
[the pinned center/axial source](sources/center_axial_law.md).
It is an input, not a new credited result. In the current notation
\(D_W=K+W+m\), chirality anticommutes with \(K\), commutes with \(W\),
and obeys \(\gamma_5^T C=C\gamma_5\). Therefore

\[
\begin{aligned}
 \det(e^{i\alpha\gamma_5})&=
           e^{i\alpha\operatorname{Tr}\gamma_5}=1,\\
 e^{i\alpha\gamma_5}D_W e^{i\alpha\gamma_5}
   &=K+(W+m)e^{2i\alpha\gamma_5}\\
   &=K+(W+m)\cos(2\alpha)
                +i\gamma_5(W+m)\sin(2\alpha).
\end{aligned}
\tag{12}
\]

All spinors and both chiralities remain. The theta weight depends
only on links and is unchanged by this fermion change of variables.
Thus its full source identity is obtained by multiplying the old
identity by \(e^{i\theta Q}\), with the entire Wilson breaking
exponential and every rotated source retained. Replacing the right
side of(12) by an unchanged Wilson action with only theta shifted is
not this finite identity.

At generic theta outside the integer multiples of pi, parity symmetry
does not exclude the full pseudoscalar mass bilinear
\(i\lambda^T C\gamma_5\lambda\). At theta equal to pi, integer charge
also makes the unnormalized weight parity invariant; this exception
must be retained.
A physical counterterm and tuning analysis must account for that
allowed channel or prove why its coefficient is fixed. This note
does not assert that a second independently tuned parameter is
necessary, and does not count an unproved continuum anomaly as a
finite Wilson Jacobian.

## 7. The user's complex coupling

With the user's convention, the exact bare-parameter relations are

\[
 \tau=\frac{\theta}{2\pi}+i\pi\beta,\qquad
 \beta=\frac{\operatorname{Im}\tau}{\pi},\qquad
 \theta=2\pi\operatorname{Re}\tau,\qquad
 e^{2\pi i\tau}=e^{-2\pi^2\beta+i\theta}
              =e^{-8\pi^2/g^2+i\theta}.
 \tag{13}
\]

The existing \(\tau_1,\tau_2\) in the Ward quotient are current
readouts, not this coupling. Their notation is preserved.
The lattice action contains two distinct gauge functions,

\[
 \frac{\beta}{4}S_W-i\theta Q
   =\frac{\tau-\bar\tau}{8\pi i}S_W
                         -i\pi(\tau+\bar\tau)Q .
 \tag{14}
\]

Consequently the earlier holomorphic continuation in beta did not
turn on theta. On physical parameters the complete cutoff functional
is not asserted to be holomorphic in tau alone. Matching the bare
coupling to a specified continuum holomorphic coupling, the axial
anomaly, its vacuum branches and the full renormalized Ward identities
are separate nonperturbative obligations.

## 8. Accepted scope to be reviewed

The new claims are the full distributional identities(8)–(10), their
all-order theta differentiation(5), and the explicit obstruction to
discarding the zero-volume charge interfaces. Equations(12)–(14)
record existing algebra and the user's coupling convention with the
correct scope. There is no claimed uniform bound on the boundary
functional, no assertion of positive transfer at general theta, and
no conclusion about the actual tuned mass.

The complete original action/source identity is pinned at commit
74550a0e38db543b07de0ee34fc4efd85aec0222, path
n1/research/cliff40_20261126/15/b08_signal/determinant/sources/current_and_ward.md,
Git blob05529a8a27a14f7d99d927dc5f1daac5a51e85f5.
The axial input is pinned at8dacbdc8b7edef99362347318f66de3fa810fbcd,
pathn1/research/stage30_20261124/wilson/axial_mass/center_axial_law.md,
Git blob32ae3aa3873b45c9a7826f49e846921b4034e075.
The complete defect input is the source cited in the packet registry.
