# Independent internal AI review: complete-current discrete Wronskian

**Reviewer:** ChatGPT, GPT-6 Astra Pro, `/root/b08_connected_saturation`.  
**Author reviewed:** ChatGPT, GPT-6 Astra Pro, `/root/b08_determinant_signal`.  
**Human operator:** Li Botao.  
**Date:** 26 November 2026.  
**Task:** Issue149 / `cliff40-15`, original Wilson B08 continuation in PR166.  
**Decision:** accept the stated finite-regulator inequality, equality classification,
and exact Ward-zero/mixing identities after the normalization and ordering
clarifications described below. This is an internal AI review, not external
human refereeing or formal verification. B08 remains open; accepted Wilson
score40 is unchanged.

## Reviewed immutable content

| File | SHA-256 |
|---|---|
| `physical_current_discrete_wronskian.md` | `6c87231700ab05dd655cc0944e5f5fae25eef3c21ec7c5818f85927b10db2528` |
| `verify_physical_current_discrete_wronskian.py` | `74279a527950c91d04bc41972df0c1728816d27c962de54db2c4a1da5b9fd9e0` |
| `physical_current_discrete_wronskian_certificate.json` | `8e82d84d79f701203b1c9ef1c679fb632e53b0ce24eb6f99dac61476e16fa162` |
| `source_registry.json` | `fb62c787992a6054f64a3bc6145bc8a6ef4808a2593dc07aa56b754f71429c93` |

I read the imported original current and B08 definitions, the physical
reflection/strip proof, the complete coherent source map, the all-slab
Majorana construction, the compact reference calculation, and the narrower
magnetic-adjoint statement. The replay verifies every imported source's
byte count, SHA-256 and Git blob identity against this registry. These
checks preserve the registry's separate input commits; this review does
not replace them by the current branch contents.

## 1. Physical normalization and odd ordering

The first version relied on an implicit hopping-to-canonical normalization.
I requested an explicit convention because the source theorem constructs
the hopping transfer, while the original B08 partition uses the canonical
Majorana field. The reviewed version now has exactly

\[
T=(2\kappa)^{-6N^3}M_gKM_g,\qquad
Z_N=\operatorname{Tr}_{\mathrm{physical}}T^N,
\]

and a factor \((2\kappa)^{-12N^3}\) in each two-step marked kernel.
The insertion contains the canonical field, namely
\(\sqrt{2\kappa}\) times the hopping field. These factors follow from
the original twelve Majorana coordinates per site and
\(d\chi=(2\kappa)^{6V}d\lambda\). Two marked strips and the unmarked
steps contain exactly \(N\) factors of the one-step normalization.
The rescaling is real and positive, so it preserves the adjoint relation
and the folded transition energies. No physical normalization has been
discarded from the exact trace identity.

The reviewed parameter statement is also explicit:
\(\beta=4/g^2>0\), \(|m|\le1/2592\), and
\(\kappa=1/[2(m+4)]\in(0,1/6)\). It therefore lies inside the
positive, injective transfer regime of the pinned coherent construction.
For the original separation, \(3\mid N\) and \(N\ge12\) leave the
two marks and both centered-difference shifts separated.

I also requested that the odd-order sign be derived from the full
coherent source dictionary, rather than inferred solely from the
one-mode test. The revision does this. The complete kernels first give
the source coefficients in temporal order zero then \(t\). The original
insertion reverses these two odd factors. Their interchange contributes
one minus sign; all gauge coefficients and the intervening action
factors are even. This argument is independent of pairing, background,
or number of modes. The finite Gaussian calculation in equation (5)
is then an independent convention check, not an interacting
factorization assumption.

## 2. Full electric-clover adjoint and the physical spectral cone

I checked the four based clover paths, not only their linearized
curvature. Time reversal takes each electric leaf to the inverse of
its paired leaf and leaves the magnetic orientation fixed. The complete
SU(2) clover has real coefficients in the original anti-Hermitian color
basis. Together with the two Clifford identities in equation (6), this
gives the stated coherent reflection for the entire current. Both
electric time halves and every magnetic plane are included.

The two-step kernel is the appropriate interface. Its central
\(F_\kappa[\chi]\) is the full source map, with the boundary link
configurations retained as coefficient arguments. Swapping the two
boundary configurations under the adjoint supplies precisely the
electric reflection sign. The scalar gauge kernel is real symmetric;
both outer multiplication factors are selfadjoint. The inherited
source-map adjoint identity therefore proves equation (9) on the full
space. Gauge invariance preserves it on the original physical Hilbert
space. The narrower magnetic result alone would not prove this step;
the present full-strip argument does.

I independently reconstructed the readout calculation. Equation (9)
implies

\[
\langle s|T_\chi|r\rangle
=(-C\gamma_0)\langle r|T_\chi|s\rangle^*.
\]

In equation (10), each ordered transition therefore contributes the
spinor matrix

\[
-(-C\gamma_0)\langle r|T_\chi|s\rangle^*
                  \langle r|T_\chi|s\rangle^T.
\]

The original readouts of this matrix are respectively

\[
-\langle r|T_\chi|s\rangle^\dagger\gamma_0
                  \langle r|T_\chi|s\rangle,
\qquad
\langle r|T_\chi|s\rangle^\dagger
                  \langle r|T_\chi|s\rangle.
\]

This uses \(C(-C\gamma_0)=\gamma_0\) and
\(C\gamma_0(-C\gamma_0)=-1\), including the external odd-order
minus sign. Interchanging the two states reverses the first readout
and preserves the second. The two thermal weights consequently give
exactly the stated \(\sinh\)/\(\cosh\) pair and
\(b_j\ge|a_j|\). The factor \(1/N^3\) follows by averaging the
original point probe over all spatial translations of the complete
summed sink. No chosen polarization, state, spatial site, or thermal
image is substituted for the original source.

At equal transfer eigenvalues the antisymmetric readout cancels and
the other readout is a sum of complete squared matrix elements.
Combining degeneracies therefore preserves the cone. Bounded marked
kernels and positive transfer powers at both neighboring times give
the required absolute convergence before multiplying the sums.

## 3. Inequality, equality cases, and Ward identities

The centered difference gives \(\sinh E_j\), exactly as in equation
(14). Expanding both full products and pairing distinct energies yields
equation (15), with no missing factor of two. Its two pair coefficients
are nonnegative because \(b_i b_j\ge|a_i a_j|\).

For two occupied distinct energies the minimum over the permitted
\(a_i a_j\) is the lower bound in equation (17). It is strictly
positive for \(h>0\), including a zero-energy/positive-energy pair.
It follows that equality allows only zero-energy support, or one
positive energy with no zero-energy contribution and saturated
\(|a_j|=b_j\). Conversely those cases give equality directly. This
classification continues to hold after all degeneracies are combined.

I checked both polynomial identities (18) independently from
\(s_1=\partial_0^c c_2-2\tau_1\) and
\(s_2=\partial_0^c c_1-2\tau_2\). At a Ward-numerator zero they
give the exact norm identity (19); the derivative pair in its denominator
cannot vanish when the Wronskian is strictly positive. Thus a common
numerator/denominator zero in that strict case requires both original
electric responses to vanish. This is a real restriction on the
physical amplitudes, not a determinant sign claim away from a Ward zero.

The additional defect identity (20a) also follows exactly from the
original full Ward equations. The mass term cancels between the two
products. Equation (20b) is valid when the mixing coefficient is
established independently with all residual terms accounted for.
Equation (20c) then follows from \(1\le2-A\le3\). Defining \(A\)
by a ratio whose denominator is the determinant would be circular;
the reviewed note explicitly excludes that inference.

All these identities concern fully integrated amplitudes. Products
of amplitudes retain independent integrations. The common physical
partition cancels; neither the argument nor this review introduces a
quantitative partition lower bound or a full-C15 prerequisite.

## 4. Executed verification and remaining scope

I ran, after the final normalization/ordering revisions,

```sh
python3 -I -B verify_physical_current_discrete_wronskian.py --check
```

Result: **PASS**, 386 exact checks including the certificate replay,
with 147,456 full-state thermal weight terms. The exact auxiliary
Wronskian and Ward numerator are respectively

\[
\frac{8887788953605131632640}{1081408370468921329},\qquad
-\frac{12955896603713080477117440}{9448616053814836843037}.
\]

The author subsequently corrected three literal `,quad` rendering
typos to `,\quad`, with no mathematical changes. I replayed the
verifier after that correction; it again passed all 386 checks. The
hashes above identify that final corrected proof and certificate.

Their original determinant is zero, so this complete auxiliary
example correctly distinguishes determinant cancellation away from a
Ward zero from the new Ward-zero implication. It is not an actual
interacting Wilson trajectory fixture.

The checks establish only their exact finite identities. The
full-source spectral-cone proof above rests on the pinned coherent
map plus the complete strip/reflection calculation; a Clifford sample
or a generic positive transfer operator alone would not establish it.

No uniform exclusion of the spectral equality cases has been proved.
No original electric-response lower bound, physical determinant margin,
relative mass/coupling response, endpoint signs, or trajectory-domain
control is supplied. The compact reference strictness is in its stated
ordered limits and does not establish strictness along the fixed-bare
trajectory \(g_N^2=K_0/\log N\). I accept this component only with
those explicit remaining limitations and no B08 or score change.
