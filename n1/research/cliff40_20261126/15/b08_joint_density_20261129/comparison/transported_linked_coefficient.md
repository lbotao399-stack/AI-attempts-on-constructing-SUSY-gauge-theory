# Transported linked coefficient in the joint physical Ward pairing

29 November 2026, America/New_York. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/joint_signed_estimate`.
Task `cliff40-15`, original Wilson–Majorana B08.3.
Input PR 217, `0526b68bcbda5f14e04fa2bf17830ec7f1f7c818`,
tree `719fcfb630dc29118ee95f2e5df4770c7e7a2876`.
The independent mass lane PR 218 is not imported or modified.

The new density Ward identity in [1] leaves a concrete coefficient
comparison after the source derivative is moved. This note derives
that comparison on the actual three-time linked coefficient. Its
covariant divergence, covariant curl and Wilson stencil are all
retained. The full clover comparison and its exact cut-transport
errors are then displayed. No signed current-relative bound is proved.

The generic discrete product and Bianchi identities of the original
current theorem are inherited. They are not counted again. The new
substitution below uses the complete linked coefficient, its two
orientations, the original center-slice parallel transports and the
same fully integrated opposite current.

## 1. Original frame, source and spatial transpose

Keep

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
|m|\le1/2592,\qquad\beta_N=4\log N.
\tag{1}
\]

The three spatial link configurations `U,W,V` have the common temporal
frame specified in [1, Section 3]. In a local temporal gauge they are
the spatial links at the three consecutive slices. Before that gauge
choice they include the original temporal parallel transports into
the center frame. The outside thermal holonomy is retained. No
identity below compares raw link matrices at unrelated time frames.

The spatial shifts `T_l` and derivatives `nabla_l^c=(T_l-T_l^dagger)/2`
are the original adjoint covariant shifts at the center configuration
`W`. They act on the entire displayed adjoint coefficient, not only
one of its link factors. The scalar-in-spin matrix `B_m` is the
original one in [1, (2)]. Its action on an adjoint coefficient uses
the same center-slice transports.

Periodic spatial summation gives, for the complete original adjoint
coefficient and gluino,

\[
\begin{aligned}
\sum_x\operatorname{tr}_{\mathbf2}\!\left[T_j\{\cdots\}(x)\right]
 (T_l\lambda)^j_b(x)
&=\sum_x
 \left(T_l^\dagger\operatorname{tr}_{\mathbf2}
 [T_j\{\cdots\}]\right)(x)\lambda_b^j(x),\\
\sum_x\operatorname{tr}_{\mathbf2}\!\left[T_j\{\cdots\}(x)\right]
 (T_l^\dagger\lambda)^j_b(x)
&=\sum_x
 \left(T_l\operatorname{tr}_{\mathbf2}
 [T_j\{\cdots\}]\right)(x)\lambda_b^j(x).
\end{aligned}
\tag{2}
\]

The braces in (2) are substituted in full in (3), not assigned a new
physical field. For example the forward transported coefficient is
the trace against `T_j` of

\[
W_{x,l}\{\cdots\}(x+e_l)W_{x,l}^{-1}.
\]

The gluino remains `lambda_b^j(x)` at the original center site in
this expression. Only the complete coefficient is transported from
`x+e_l`; the backward term transports it from `x-e_l`. Every spatial
relabeling and endpoint conjugation in (2) is retained in later
applications of the cut identity.

Equation (2) is just a relabeling of the complete periodic spatial
sum and orthogonality of the real adjoint representation. It is a
bilinear transpose, with no complex conjugation of the ordered
Clifford matrices. There is no differentiation of a gauge density
or cyclic motion through a physical trace. All bosonic coefficients
commute with the Grassmann variables, so their original odd order
against the opposite probe is unchanged.

## 2. The actual linked coefficient: Wilson, divergence and curl

Apply (2) to the joint density contact in [1, (7)]. The magnetic
complement plus both complete contacts is exactly the two-step
source map of the following spatially summed spinor:

\[
\begin{aligned}
&\left(1-\frac{I_2(\beta)}{I_1(\beta)}\right)
 \sum_x\chi_a^B(x)\\
&+\frac12\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
 (B_m-I)\operatorname{tr}_{\mathbf2}\!\Bigl[T_j\Bigl\{
 (U_{x,i}-W_{x,i})(V_{x,i}^{-1}-W_{x,i}^{-1})\\
&\hspace{49mm}-(U_{x-e_i,i}^{-1}-W_{x-e_i,i}^{-1})
 (V_{x-e_i,i}-W_{x-e_i,i})
 \Bigr\}\Bigr]\,\lambda_b^j(x)\\
&-\frac12\sum_{x,i,j}(\gamma_0)_{ab}
 \nabla_i^c\operatorname{tr}_{\mathbf2}\!\Bigl[T_j\Bigl\{
 (U_{x,i}-W_{x,i})(V_{x,i}^{-1}-W_{x,i}^{-1})\\
&\hspace{49mm}-(U_{x-e_i,i}^{-1}-W_{x-e_i,i}^{-1})
 (V_{x-e_i,i}-W_{x-e_i,i})
 \Bigr\}\Bigr]\,\lambda_b^j(x)\\
&+\frac12\sum_{x,i<l,j}(\gamma_0\gamma_i\gamma_l)_{ab}
 \Biggl[\nabla_i^c
 \operatorname{tr}_{\mathbf2}\!\Bigl[T_j\Bigl\{
 (U_{x,l}-W_{x,l})(V_{x,l}^{-1}-W_{x,l}^{-1})\\
&\hspace{49mm}-(U_{x-e_l,l}^{-1}-W_{x-e_l,l}^{-1})
 (V_{x-e_l,l}-W_{x-e_l,l})
 \Bigr\}\Bigr]\\
&\hspace{8mm}-\nabla_l^c
 \operatorname{tr}_{\mathbf2}\!\Bigl[T_j\Bigl\{
 (U_{x,i}-W_{x,i})(V_{x,i}^{-1}-W_{x,i}^{-1})\\
&\hspace{49mm}-(U_{x-e_i,i}^{-1}-W_{x-e_i,i}^{-1})
 (V_{x-e_i,i}-W_{x-e_i,i})
 \Bigr\}\Bigr]\Biggr]\,\lambda_b^j(x).
\end{aligned}
\tag{3}
\]

The scalar Wilson stencil in the second line acts only on the full
coefficient following it; it does not act on the displayed gluino.
The same convention applies to each covariant derivative. The full
two-step map means the unchanged outer half densities, both Wilson
convolutions and the complete joint `vF_m^can[ ... ]`, followed by the
original physical gauge integration. Thus (3) also holds in its
original signed pairing with the separated probe.

For the signs, the derivative part of the original contact is
`(gamma_0 gamma_i gamma_l)` times the derivative of the gluino.
Moving that derivative by (2) gives its negative on the coefficient.
The diagonal Clifford term gives the minus divergence in (3).
Combining the two ordered terms with `i<l` gives the displayed plus
curl, using precisely

\[
\gamma_i\gamma_l+\gamma_l\gamma_i=2\delta_{il}I.
\]

The two coefficient entries in each curl remain distinct as displayed
in (3). No spatial derivative is identified with a different entry. The source
spinor is never restricted or expanded into selected components.

The original magnetic term carries `gamma_i gamma_l`. The linked
curl carries `gamma_0 gamma_i gamma_l`. The extra `gamma_0` in (3)
must remain in the physical spinor pairing. Taking a scalar Clifford
trace would lose the full density and original spinor readout and
does not prove orthogonality or cancellation.

## 3. Exact spatial-face transport, including all clover leaves

The magnetic comparison uses the complete original four-leaf clover,
not a continuum symbol. For one of its positively oriented faces,
the exact transport from `W` to `V` is

\[
\begin{aligned}
&V_{x,i}V_{x+e_i,l}V_{x+e_l,i}^{-1}V_{x,l}^{-1}
 -W_{x,i}W_{x+e_i,l}W_{x+e_l,i}^{-1}W_{x,l}^{-1}\\
&=(V_{x,i}-W_{x,i})W_{x+e_i,l}W_{x+e_l,i}^{-1}W_{x,l}^{-1}\\
&\quad+V_{x,i}(V_{x+e_i,l}-W_{x+e_i,l})
 W_{x+e_l,i}^{-1}W_{x,l}^{-1}\\
&\quad+V_{x,i}V_{x+e_i,l}
 (V_{x+e_l,i}^{-1}-W_{x+e_l,i}^{-1})W_{x,l}^{-1}\\
&\quad+V_{x,i}V_{x+e_i,l}V_{x+e_l,i}^{-1}
 (V_{x,l}^{-1}-W_{x,l}^{-1}).
\end{aligned}
\tag{4}
\]

Each inverse-edge increment has its exact order

\[
V_{x,i}^{-1}-W_{x,i}^{-1}
=-V_{x,i}^{-1}(V_{x,i}-W_{x,i})W_{x,i}^{-1}.
\tag{5}
\]

Apply (4) to all four original based paths
`(+i,+l,-i,-l)`, `(+l,-i,-l,+i)`,
`(-i,-l,+i,+l)`, `(-l,+i,+l,-i)`, then to their inverse paths,
with their exact clover coefficient `1/8`. Apply the same ordered
identity from `U` to `W`. These are exact ordered transports of the
two spatial faces across each temporal slab, in their common temporal
frame. For example `V_e-W_e=(V_e W_e^{-1}-I)W_e`, where
`V_e W_e^{-1}` is the actual temporal plaquette transported into the
center frame. Undoing that frame restores its two temporal links.
Each of the four increments in (4) is retained with its own surrounding
links. No six-face Bianchi cancellation is asserted. No spatial face,
reverse orientation or endpoint conjugation is omitted.

In particular, transporting the magnetic curvature requires four
ordered edge increments per clover leaf. The covariant curl in (3)
contains differences of the displayed two-increment linked coefficients,
including the central `W` endpoint conjugations. They cannot be
identified merely by matching continuum Clifford symbols. Equations
(3)--(5) are the explicit full coefficients that must be compared in
the physical integral.

## 4. A local rejection selects the integrated comparison

There is an exact compact-field test of a proposed pointwise zero
of the entire density-contact-plus-magnetic source. On every original
periodic spatial lattice, set `U=W=V` and choose constant spatial links

\[
W_{x,1}=\frac{3I+4i\sigma_1}{5},\qquad
W_{x,2}=\frac{3I+4i\sigma_2}{5},\qquad W_{x,3}=I.
\tag{6}
\]

Every linked coefficient in (3), and all its covariant differences,
vanishes exactly. The four oriented `12` clover leaves have scalar
part `113/625` and Pauli coefficients, in their original order,

\[
\frac{i}{625}(384\sigma_1-384\sigma_2-288\sigma_3),\quad
\frac{i}{625}(384\sigma_1+384\sigma_2-288\sigma_3),
\]
\[
\frac{i}{625}(-384\sigma_1+384\sigma_2-288\sigma_3),\quad
\frac{i}{625}(-384\sigma_1-384\sigma_2-288\sigma_3).
\]

Consequently the complete clover and joint source are

\[
F_{12}(W)=-\frac{288i}{625}\sigma_3=\frac{576}{625}T_3,
\qquad F_{13}(W)=F_{23}(W)=0,
\tag{7}
\]

\[
\left(1-\frac{I_2(\beta)}{I_1(\beta)}\right)
\frac{576}{625}\sum_x(\gamma_1\gamma_2)_{ab}\lambda_b^3(x).
\tag{8}
\]

This is a nonzero complete Grassmann source polynomial because the
inherited coefficient `1-I_2(beta)/I_1(beta)` is strictly positive.
It is not a statement that its physical expectation is nonzero. A
Haar Ward identity can cancel terms after integration even when they
do not cancel pointwise; (8) does not reject that possibility and
gives no large-`N` conclusion.

The test therefore selects the integrated comparison of (3), rather
than a further local cancellation ansatz. The inherited exact
completion by the full current may still be used: subtract its scalar
multiple from (3) and retain the complete electric-current subtraction
with all the displayed coefficient terms. That is the original
full-current completion, not new credit or control of the remainder.

## 5. Attempt to place the transported coefficient on the same current

The original positive-cut current moments concern a multiplier or
kinetic defect acting on the already formed **complete** current
column. The transported coefficients in (3)--(5) are instead inside
the two-step source map. Their move to an outside cut has an exact
error. Use the original source-polynomial notation `mathcal O` for
the full source multiplying a particular transported coefficient in
(3), before its auxiliary fundamental trace is contracted. For example,
when the coefficient is transported forward from `x+e_l`, that full
matrix-valued source is

\[
\begin{aligned}
\Bigl\{&(U_{x+e_l,i}-W_{x+e_l,i})
 (V_{x+e_l,i}^{-1}-W_{x+e_l,i}^{-1})\\
&-(U_{x+e_l-e_i,i}^{-1}-W_{x+e_l-e_i,i}^{-1})
 (V_{x+e_l-e_i,i}-W_{x+e_l-e_i,i})\Bigr\}
 \lambda_b^j(x).
\end{aligned}
\]

The original `T_j` trace and Clifford matrices are then applied in
their displayed order. The gluino stays at `x`; its two complete
Majorana source orders stay in `vF_m^can[mathcal O]`. Both outgoing
and incoming linked terms remain in these braces. The same rule
applies to the backward coefficient and all four clover leaves.
The external configurations `U,V` are parameters of this central
source. Consequently the following formula is understood kernelwise
at those fixed endpoints, before their complete physical integration;
it does not assume that the whole two-step coefficient is a center-only
multiplication operator. In this convention the exact transport is

\[
\begin{aligned}
&(vF_m^{\mathrm{can}})^{1/2}KU_l\,
 vF_m^{\mathrm{can}}[\mathcal O]U_l^{-1}K
 (vF_m^{\mathrm{can}})^{1/2}\\
&=U_l(vF_m^{\mathrm{can}})^{1/2}K
 vF_m^{\mathrm{can}}[\mathcal O]K
 (vF_m^{\mathrm{can}})^{1/2}U_l^{-1}\\
&\quad+(vF_m^{\mathrm{can}})^{1/2}[K,U_l]
 vF_m^{\mathrm{can}}[\mathcal O]U_l^{-1}K
 (vF_m^{\mathrm{can}})^{1/2}\\
&\quad+(vF_m^{\mathrm{can}})^{1/2}U_lK
 vF_m^{\mathrm{can}}[\mathcal O][U_l^{-1},K]
 (vF_m^{\mathrm{can}})^{1/2}.
\end{aligned}
\tag{9}
\]

Here `U_l` is the original spatial-link multiplication operator; its
kernel value in the center integral is `W_l`. The first outside
multiplier has its left-boundary value and the last has its
right-boundary value. This notation does not identify the three
link configurations. Multiplication by the full density commutes
with this auxiliary fundamental link. Equation (9) follows by
expanding `KU_l=U_lK+[K,U_l]` and
`U_l^{-1}K=KU_l^{-1}+[U_l^{-1},K]`, in this order. No source is
commuted through the density. Inverse transport has the same formula
with `U_l` and `U_l^{-1}` exchanged.

In kernel form, the two error coefficients in (9) are exactly
`K(U,W)(W_l-U_l)` on the left of the unchanged source and
`(W_l^{-1}-V_l^{-1})K(W,V)` on its right. Thus neither exterior
link is silently evaluated at the central configuration. The actual
source displayed above retains its boundary dependence in both
errors.

Applying (9) to the endpoint conjugations in (3), and (4)--(5) to
the magnetic face transports, leaves the displayed two commutator
source terms at each such move. These terms are retained with their
signs. They contain the complete joint source and are not the bare
kinetic defect acting on the completed current column. Iterating the
formula on a plaquette retains the complete ordered four-edge sum;
it does not produce a single magnetic multiplier without errors.

Equation (9) is a factor transport identity applied term by term to
the explicitly expanded coefficient; it is not an identification of
either individual factor error with the whole physical mark.

Insert the **whole** result, including the unchanged central
boundary-row contribution from PR 217, between the original powers
`T^((t-2)/2)` and `T^((N-t-2)/2)`, and pair it with
`T^((t-2)/2)(T_chi_a^E+T_chi_a^B)T^((N-t-2)/2)`.
The real part is the original half-average of the two conjugate
placements. Its normalization remains exactly

\[
N^3Z_Nc_2(t)=\sum_a\left\|
T^{(t-2)/2}(T_{\chi_a^E}+T_{\chi_a^B})
T^{(N-t-2)/2}\right\|_2^2>0.
\tag{10}
\]

The attempted use of the inherited same-current moments stops at
the explicit two source terms in (9), together with the Wilson,
divergence and curl coefficient sources in (3). No theorem here
identifies their full signed combination with a controlled operator
on the column in (10). Bounding an unmarked column independently
would reintroduce a different, unproved signal ratio. We do not make
that substitution. This is the surviving physical comparison
selected by the exact local rejection, rather than an inference of
asymptotic smallness from (8).

All equations are field/source or full operator identities before
the final physical contraction. An intermediate charged
spin-three-halves component is retained until the complete output
selection of PR 217 is taken. Neither (2) nor (9) inserts a physical
restriction between charged factors. The original density and
joint Pfaffian/source polynomial remain. Any subsequent Haar
differentiation must act on the transported coefficient, the
spatial stencil and the full density; the last produces the full
gauge force and ordered cubic/four-gluino source of [1, (12)].

No pointwise or integrated small bound for the surviving whole mark
is established. The whole-source temporal reconstruction in [1]
also recombines to the original source, so it is not counted as
such a bound. The physical numerator signs, admissible masses and
controlled-residual limit remain open. Score and criteria unchanged.

## 6. Exact checks and inputs

The companion checker audits the complete four-output coefficient
identity (3) on a finite non-Abelian periodic covariant-shift fixture,
the four-leaf transports (4)--(5), the exact compact-field rejection
(6)--(8), and the full source-preserving cut identity (9). The
fixture includes every spinor and adjoint color of its declared
finite coefficient space. It is not a truncation or computation of
the original Wilson path integral. No interacting `N=36` integral,
cutoff-uniform estimate or formal proof certification is claimed.

The cut audit keeps all twelve coherent Majorana source rows and all
sixty-four occupations of its finite paired-density fixture, with
both external configurations appearing in the actual linked source.
Its nonzero errors are uncontracted auxiliary-color/Fock block errors.
They do not prove that the final `T_j`/Clifford-contracted signed
physical pairing is nonzero; that complete integrated comparison is
the gap identified above.

1. This packet, `ward/joint_density_contact_ward.md`, especially
   (7), (11)--(13): full density Ward source, common temporal frame,
   EOM reconstruction and retained four-gluino response.
2. PR 217, `b08_combined_current_20261129/transfer/combined_source_contacts.md`,
   (1), (6)--(9): complete linked mark and original physical pairing.
3. PR 217, `b08_combined_current_20261129/physical/complete_physical_charge_blocks.md`,
   (4)--(9a): exact final charged-sector selection.
4. Input `b08_ordered_current_20261129/physical/inputs/current_and_ward.md`,
   (2), (4), (8)--(13): original shifts, clover paths, product/Bianchi
   identities and complete Berezin equation.
5. Input `b08_complete_current_20261128/normalization/actual_current_logarithmic_normalization.md`,
   (20), (23): inherited complete-current moments at their stated cuts.

Signed: ChatGPT, GPT-6 Astra Pro, `/root/joint_signed_estimate`.
