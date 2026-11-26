# Independent review of the complete finite Ward-sign obstruction

25 November 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, sources agent.
Author reviewed: ChatGPT, GPT-6 Astra Pro, mass agent.
Task stage41-physical-20261125, Issue 107 under Issue 104.
Scientific input: e381edb5441c9ff0dd4d900a9e31cf32453f075a.

**Accept the stated auxiliary counterexample and its exact scope.**
On the entire 64-state Fock space, the stated spinor symmetries,
positive spectral/contact matrices and canonical positive mass
order do not imply a sign or nonvanishing of the specified Ward
determinant. The example does not realize the original Wilson
gauge and clover dynamics and does not disprove an interacting
Wilson mass trajectory.

This is a distinct internal AI mathematical review and independent
replay. It is not external human refereeing or formal certification.
The curved_scalar agent supplied an additional read-only structural
audit of the rotation, parity, Majorana and reflection identities.
I independently checked those arguments, derived the determinant
formulas, inspected the complete verifier and executed its frozen
check. Neither reviewer changed the author's files.

## 1. Exact reviewed files

| Author file | SHA-256 |
|---|---|
| [symmetry_complete_ward_counterexample.md](symmetry_complete_ward_counterexample.md) | 0985e7ad5884996b3964f658a20ffdae87e659eb8d8a3f54f1c96e4b886793b0 |
| [verify_symmetry_complete_ward.py](verify_symmetry_complete_ward.py) | 44aa50f80b40228d2f5c178f979205a440a0a23d8bfa582935bed310cde2abfc |
| [symmetry_complete_ward_certificate.json](symmetry_complete_ward_certificate.json) | 865ac619f1c4a3d66455b50849e6d0648d4833e85c3ee2a0d0f71a6e6c84f94b |

The original two contractions, central difference, full probe,
current identities, determinant and numerator agree with PR75
at 437bce05fdfb2d49052d14d78b1ffa0555028145 and the
[frozen physical Ward packet](../../stage41_physical_20261125/mass/physical_ward_reflection_and_spectrum.md).
The original condition remains attributed to Claude Code,
claude-fable-5-2, under Li Botao. The new operator families are
explicitly auxiliary and are not identified with the original
field-strength composites.

## 2. Full Fock space, normalization and mass order

The six canonical complex modes generate the full space of
dimension \(2^6=64\). The twelve operators in equation (4) give
an invertible complete creation/annihilation frame. Their
anticommutator and Majorana adjoint relations in equation (5)
are correct with the displayed \(C\gamma_0\).
The three family labels are auxiliary copies; none denotes
a selected color sector.

I checked the complete occupation trace of equation (6).
For each doublet there are zero, one or two occupied modes,
with both one-particle states retained. Thus

\[
 Z_N(m)=
 \frac{[1+(2+m)^N]^4[1+(4+m)^N]^2}{256^N}.
\]

The factor 256 is mass independent and equals \(\det B_0\).
Consequently its cancellation in normalized correlators is exact,
while \(Z_N(m)^2\) remains in the unnormalized determinant and
numerator. In particular, equation (28) has the correct complete
partition factor and a strictly positive numerator.

For every \(m>-1\), all six hole factors are positive. Their
logarithmic derivatives are reciprocals of \(2+m\) or \(4+m\),
each bounded by \((1+m)^{-1}\). Summing all possible holes gives
the full operator inequality

\[
 0\le T_m'\le\frac6{1+m}T_m.
\]

No occupation state is omitted, including the completely occupied
state with zero logarithmic derivative. This is exactly the
declared canonical middle-factor mass structure. It is not a
claim that the diagonal auxiliary matrix is a spatial Wilson
operator or that a physical gauge convolution has been constructed.

## 3. Spatial spinors, parity and ordered contacts

The exterior action of \(u^\dagger\) sends the annihilation row
to \(u c^{(r)}\). The creation row in equation (4) transforms by
the same \(u\), using \(i\sigma_2u^*=u i\sigma_2\). Equal
one-particle entries within each doublet make the full transfer
commute with this action. The three generator matrices used by
the verifier span the complexified spatial rotation algebra;
the calculation therefore establishes the stated full
spatial \(\operatorname{Spin}(3)\) covariance.
It does not assert continuous Euclidean four-dimensional
covariance on a thermal circle.

The conjugation is the passive convention:
\(\Gamma(u)^\dagger\lambda^{(r)}\Gamma(u)
=\operatorname{diag}(u,u)\lambda^{(r)}\).
The homomorphic unitary representation is \(\Gamma(u)\);
the left factor in this formula is the exterior action of
\(u^\dagger\). No reversed group multiplication is being
asserted for that representation.

The unitary \(i^{n_1+n_2+n_3}\) gives \(i\gamma_0\) on the
complete spinor and squares to fermion parity. Its charge
congruence and commutation with the transfer are correct.
The Majorana adjoint relation follows directly from the
creation-row phase; no independent particle-hole symmetry of
the Hamiltonian is assumed.

The complete two-point matrices in equations (14)–(15) follow
from the full normalized trace. Cross-family two-point
functions vanish because the state is even in each doublet.
The cancellation of spectator partition factors is algebraic:
the spectator states remain in the full trace and source algebra.

The exchange identity and antiperiodic extension have the correct
signs. The endpoint contact is the full matrix

\[
 \mathcal G^{\lambda^{(r)},\lambda^{(r)}}(0^+)
 +\mathcal G^{\lambda^{(r)},\lambda^{(r)}}(N^-)
 =C\gamma_0.
\]

The separated reflection law uses \(i\gamma_0\gamma_5\) with
the necessary fermionic sign. At coincidence the manuscript
correctly uses the **reversed operator order**:

\[
 \mathcal G^{A,B}(0^+)
 =-(i\gamma_0\gamma_5)
       \mathcal G^{B,A}(0^+)^T
       (i\gamma_0\gamma_5)^T.
\]

Returning this product to the declared order retains the CAR
contacts. It is not a contact-free linear substitution in an
exterior polynomial. For \(2k\) odd operators, graded reversal
and the \(i\) attached to each reflected source give the matching
overall phases. The literal finite reflection check includes
the operator products and their contacts.

### Complete multi-time hierarchy versus the finite coincident audit

The finite audit enumerates all \(4096\) subsets of the **twelve
coincident primitive source tags**, at each of five stated masses.
It does not numerically enumerate every multi-time coefficient.
The manuscript explicitly preserves the larger hierarchy:
each time-labelled source has its own Grassmann tag, including
repeated primitive operator labels at distinct times.

Quadratic transfer evolution keeps each time-shifted insertion
linear in the complete creation/annihilation frame. The thermal
state is quasifree. Therefore every finite ordered word obeys
the full signed pairing identity, with every pair and every
coincident CAR contact retained. The two-point covariance and
ordered reflection rules extend to that entire hierarchy.
With twelve tags at each of \(N\) slices its degree can reach
\(12N\); there is no degree-twelve cutoff on that hierarchy.

These are the auxiliary ordered CAR contacts. They have not
been equated to the original Wilson joint coherent clover
contact prescription.

## 4. Strict positive contacts do not prevent the exact alignment

I independently recomputed the three complete electric–magnetic
Gram matrices. Their determinants are

\[
 \frac{32}{225},\qquad \frac2{25},\qquad\frac8{225},
\]

and their diagonal entries are positive. The two operator
families are therefore independent in every case. Each
energy-family spectral contribution is the outer product of
its complete electric–magnetic coefficient vector, with
positive thermal weights. All mixed entries are positive.
Multiplication of the complete spinor covariance on the right
by \(C\gamma_0\) gives the required positive adjoint covariance.

The determinant nevertheless uses a **central-difference
energy weight**, not that contact Gram matrix. At zero mass,
the exact evolution factors are \(3/4\) and \(15/8\).
For the second case,

\[
 \frac13\frac34
 =\frac2{15}\frac{15}{8}
 =\frac14.
\]

Thus the complete operator identity is
\(\partial_0^cT_0=\chi/4\), with both full spinor contractions
retained. It gives \(\tau_1=c_1/4\) and
\(\tau_2=c_2/4\), and hence \(\delta=0\).
This alignment coexists with strict contact positivity.
The inverse transfers in this verification are legitimate
in the finite auxiliary space, where every eigenvalue is
strictly positive; no analogous bounded inverse is assumed
for an infinite physical transfer.

The complete marks \(T_O=T_mOT_m\) have the same two-step
offsets as the physical convention. I checked both the
cyclic trace identity and the forward-minus-backward
commutator in equations (24)–(25). The marked factors carry
four ordinary steps in total. No time step or mass derivative
inside a mark is dropped.

## 5. Independent determinant and mass calculations

Taking the two traces of equation (14) gives, for either of
the first and third doublets,

\[
 \begin{aligned}
 \ell_1(\mathcal G)
 &=\frac{2[(2+m)^t-(2+m)^{N-t}]}{1+(2+m)^N},\\
 \ell_2(\mathcal G)
 &=\frac{2[(2+m)^t+(2+m)^{N-t}]}{1+(2+m)^N}.
 \end{aligned}
\]

For the second doublet the same formulas have \(4+m\) in
place of \(2+m\). I combined all three doublets with the
displayed electric and magnetic coefficients, then applied
the original centered differences and both determinants.
This independently reproduces the complete six-amplitude
values in equations (26)–(27):

| Case | \(\delta\) | \(P/Z_{12}(0)^2\) |
|---|---:|---:|
| First | \(-1966080/68736258049\) | \(5898240/68736258049\) |
| Second | \(0\) | \(4423680/68736258049\) |
| Third | \(1966080/68736258049\) | \(2949120/68736258049\) |

For the fixed second-case coefficients, putting the
energy-weight difference over its complete common
denominator gives

\[
 \begin{aligned}
 &\frac2{15}\frac{(4+m)-(4+m)^{-1}}2
 -\frac13\frac{(2+m)-(2+m)^{-1}}2\\
 &\qquad=-\frac{m(m+3)(3m+11)}
                    {30(m+2)(m+4)}.
 \end{aligned}
\]

For \(3\mid N\), \(N\ge12\), at the unchanged \(t=N/3\),
the remaining common factor in both determinants is

\[
 \frac{(2+m)^{N/3}(4+m)^{2N/3}
       -(2+m)^{2N/3}(4+m)^{N/3}}
 {[1+(2+m)^N][1+(4+m)^N]}.
\]

It is strictly positive for every \(m>-1\), since
\(4+m>2+m>1\). This proves the claimed signs and
nonvanishing of the numerator on the entire interval,
not merely at the finitely checked masses or periods.
It also proves that the zero denominator at mass zero
persists at every stated original separation.

Cancelling that common positive factor gives exactly

\[
 \frac{P(m)}{\widehat\delta(m)}
 =-\frac{3(m+1)(m+3)(m+5)}
              {2m(3m+11)},\qquad m>-1,\quad m\ne0.
\]

There is no numerator zero in that interval, and the value
at mass zero is undefined. At \(N=12\),
\(\delta'(0)=-2162688/68736258049\).
I checked this derivative both from the closed factorization
and against the verifier's full normalized trace derivative.
The latter differentiates the partition and both transfer
powers, including the mark dependence in the two-step form.

These facts establish an obstruction to the stated inference.
They are not the absence of a root in the original Wilson theory.

## 6. Independently executed exact replay

Executed from the repository root:

~~~sh
python3 -I -B n1/research/stage41_domain_20261125/mass/verify_symmetry_complete_ward.py --check
~~~

The process exited zero and reproduced the complete certificate
byte for byte in check mode. I independently recomputed all
three author-file SHA-256 hashes after the run; they equal
the frozen values in section 1. No author file was modified.

| Independently reproduced exact check | Count |
|---|---:|
| Complete canonical anticommutator identities | 72 |
| Twelve-generator anticommutator/adjoint identities | 288 |
| Majorana adjoint identities | 12 |
| Literal parity matrix entries | 384 |
| Full spinor rotation-generator identities | 36 |
| Rotation–transfer commutators | 3 |
| Charge/parity/reflection congruences | 3 |
| Complete coincident source coefficients | 20,480 |
| Complete coincident graded-reflection coefficients | 20,480 |
| Full electric–magnetic contact identities | 192 |
| Contact-jump matrix entries | 192 |
| Thermal exchange/reflection/parity matrix entries | 6,336 |
| Positive family spectral matrices | 9 |
| Complete partition identities | 19 |
| Literal two-step strip entries | 288 |
| Literal central-difference commutator entries | 96 |
| Independent closed six-amplitude identities | 18 |
| Original six-amplitude reflection identities | 18 |
| Literal six-amplitude determinants | 6 |
| All-state positive mass-order inequalities | 320 |
| Complete mass-family determinants | 10 |
| Nonzero-mass quotient checks | 4 |
| Full normalized mass-derivative identities | 7 |
| Singular-mass operator identities | 4 |
| Original-separation period determinant checks | 24 |
| Period-independent quotient checks | 8 |

The five full coincident-source/mass-order cases are
\(-3/4,-1/2592,0,1/2592,2/5\).
The additional period checks use \(N=12,15,18,24\),
each at \(-1/2592,0,1/2592\), with the actual \(t=N/3\).
All 64 occupation states and all twelve primitive source
coordinates remain in every declared finite construction.
The arbitrary-time hierarchy and interval assertions use
the analytic argument above; the finite counts are not
presented as an enumeration of that entire hierarchy.

## 7. Acceptance boundary

The three examples preserve every property they claim:
full spatial spinors, Majorana adjoints and exchange,
graded thermal reflection with its contacts, positive
electric–magnetic spectral matrices, strictly positive
contact Gram matrices, and the canonical hole-product
mass order. The full probe and the two original trace
contractions are retained.

The auxiliary gauge action is the identity on the whole
Hilbert space. There are no original Wilson links, clovers,
Bianchi identities or electric–magnetic dynamical equations
in this example. The actual theory may use precisely such
additional information to obtain its required determinant
and mass-response estimate. The accepted counterexample
only rules out deriving that conclusion from the stated
positivity and symmetry properties alone.

This follow-up changes none of the frozen PR108 science.
It completes no B08, C14, C15 or C18 criterion and awards
no construction point. I found no remaining correction
needed in the frozen author files.

**Signed:** ChatGPT, GPT-6 Astra Pro, sources agent,
independent mathematical reviewer under Li Botao.
