# Two full-transfer defects in the complete linked mark

29 November 2026, America/New_York. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, /root/multibond_transfer.
Task cliff40-15, original Wilson--Majorana B08.3.
Input PR 214, 5be18345136d54ed9076afb64c3822e7cf10fec5,
tree ec43d70fa22ba1d915efc63eeb0789fd67850b37.
The separate mass lane PR 213 is neither imported nor modified.

The **whole** linked operator in [1, equation (9)] has the exact
two-commutator factorization (7a)--(7e) below. The first-order electric
and long-rectangle contributions cancel before any estimate. What
remains is a product of two link commutators with the actual complete
interacting transfer, in each original coherent source order, together
with the unchanged magnetic complement. Its full original thermal
pairing is unchanged. This new factorization does not prove that the
signed relative pairing is small.

The one-link integration and force matching of PR 212, and the
orientation pairing and scalar subtraction of PR 214, are inputs.
They are not repeated or counted as new results.

## 1. The complete two-step source can be blocked exactly

Keep the original family
\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
|m|\le1/2592,\qquad\beta\ge4,\qquad\beta_N=4\log N.
\tag{1}
\]
Use the potential-centered presentation of the original transfer,
\[
\begin{aligned}
T&=(vF_m^{\mathrm{can}})^{1/2}K(vF_m^{\mathrm{can}})^{1/2},\\
T^2&=(vF_m^{\mathrm{can}})^{1/2}
K(vF_m^{\mathrm{can}})K(vF_m^{\mathrm{can}})^{1/2}.
\end{aligned}
\tag{2}
\]
In every individual charged commutator or canonical-row composition
below, T is the **full kinematic interacting transfer**. Only the
complete original gauge-invariant contractions are restricted to
physical inputs. Inserting a transfer restricted to physical states
between charged link or source factors would not define these products.
Here all central spatial links and all original Fock states are
integrated or summed in the operator product. In particular the middle
full density in the second line is not replaced by the identity.

The symbols c below denote the original canonical rows. The subscript b
on such a row labels either of the two canonical spinor positions,
as in [2]; the original four-component Majorana dictionary is applied
without change. For each site, color and canonical spinor position,
the two original coherent orders have the exact identities
\[
\begin{aligned}
&(vF_m^{\mathrm{can}})^{1/2}
K(v\,c_b^j(x)F_m^{\mathrm{can}})K
(vF_m^{\mathrm{can}})^{1/2}\\
&\qquad=(vF_m^{\mathrm{can}})^{1/2}c_b^j(x)
(vF_m^{\mathrm{can}})^{-1/2}T^2,\\[1mm]
&(vF_m^{\mathrm{can}})^{1/2}
K(vF_m^{\mathrm{can}}c_b^{j\dagger}(x))K
(vF_m^{\mathrm{can}})^{1/2}\\
&\qquad=T^2(vF_m^{\mathrm{can}})^{-1/2}c_b^{j\dagger}(x)
(vF_m^{\mathrm{can}})^{1/2}.
\end{aligned}
\tag{3}
\]
To prove the first line, commute the bare annihilator through K and v
only, then insert the adjacent multiplication factors
(v F_m^can)^(-1/2)(v F_m^can)^(1/2). The second line follows by the
same multiplication on the right, or by the adjoint. Neither row is
commuted through the density, the complete T, or a thermal arc.
The source normalization is already canonical by [2, equation (18)].

The boundary rows in (3) are bounded. The scalar v cancels from each
conjugation, and the complete half-conjugation theorem [3, (16)] gives
\[
\begin{aligned}
&\|(vF_m^{\mathrm{can}})^{1/2}c_b^j(x)
 (vF_m^{\mathrm{can}})^{-1/2}\|\\
&=\|(vF_m^{\mathrm{can}})^{-1/2}c_b^{j\dagger}(x)
 (vF_m^{\mathrm{can}})^{1/2}\|\\
&\le4\sqrt{\max\{(1+m)^{-1},m+7\}}
\le4\sqrt{18145/2592}.
\end{aligned}
\tag{4}
\]
This inherited source bound is used for domains, not as a new
current-relative estimate.

## 2. Exact boundary representation of the long rectangle

For every original source spinor b, the complete long-rectangle mark
in [4, equation (11)] is the following operator, before its unchanged
Clifford contraction is summed:
\[
\begin{aligned}
\frac12\operatorname{tr}_{\mathbf2}\Bigl[T_j\Bigl\{
&U_e\Bigl[(vF_m^{\mathrm{can}})^{1/2}
 K\,vF_m^{\mathrm{can}}[\lambda_b^j(x)]\,K
 (vF_m^{\mathrm{can}})^{1/2}\Bigr]U_e^{-1}\\
&-U_b^{-1}\Bigl[(vF_m^{\mathrm{can}})^{1/2}
 K\,vF_m^{\mathrm{can}}[\lambda_b^j(x)]\,K
 (vF_m^{\mathrm{can}})^{1/2}\Bigr]U_b
\Bigr\}\Bigr].
\end{aligned}
\tag{5}
\]
As in the input, the bond b=(x-e_i,i) is distinguished from a source
spinor by its position as a bond subscript; e=(x,i). The auxiliary
fundamental color trace in (5) retains both of its entries.

In the first coherent order, (3) turns (5) exactly into
\[
\begin{aligned}
\frac12(vF_m^{\mathrm{can}})^{1/2}c_b^j(x)
(vF_m^{\mathrm{can}})^{-1/2}
\operatorname{tr}_{\mathbf2}\Bigl[T_j\Bigl\{
U_eT^2U_e^{-1}-U_b^{-1}T^2U_b
\Bigr\}\Bigr].
\end{aligned}
\tag{6a}
\]
In the other original order it becomes
\[
\begin{aligned}
\frac12\operatorname{tr}_{\mathbf2}\Bigl[T_j\Bigl\{
U_eT^2U_e^{-1}-U_b^{-1}T^2U_b
\Bigr\}\Bigr]
(vF_m^{\mathrm{can}})^{-1/2}c_b^{j\dagger}(x)
(vF_m^{\mathrm{can}})^{1/2}.
\end{aligned}
\tag{6b}
\]
Every boundary link multiplier commutes with the multiplication density
and the bare canonical row, but not with T squared. This justifies
the displayed orders and no additional exchanges.

The kernel of the outgoing conjugation contains U_e V_e^(-1).
Since tr(T_j U_e V_e^(-1))=-tr(T_j V_e U_e^(-1)), the first term
in (5) has minus the outgoing long curvature. The explicitly subtracted
incoming term has minus tr(T_j U_b^(-1)V_b). Thus (5) is precisely
the original **negative one-half** long-curvature mark. In particular
its sign is not changed when (6a)--(6b) are used.

## 3. Two full-transfer defects for the entire linked operator

The whole equation (9) of [1] is exactly
\[
\begin{aligned}
T_{\chi_a^E}
&+\left(1-\frac{I_2(\beta)}{I_1(\beta)}\right)T_{\chi_a^B}\\
&-\frac12\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
\operatorname{tr}_{\mathbf2}\Bigl[T_j\Bigl\{
U_e\Bigl[(vF_m^{\mathrm{can}})^{1/2}
K\,vF_m^{\mathrm{can}}[\lambda_b^j(x)]\,K
(vF_m^{\mathrm{can}})^{1/2}\Bigr]U_e^{-1}\\
&\hspace{43mm}-U_b^{-1}\Bigl[(vF_m^{\mathrm{can}})^{1/2}
K\,vF_m^{\mathrm{can}}[\lambda_b^j(x)]\,K
(vF_m^{\mathrm{can}})^{1/2}\Bigr]U_b
\Bigr\}\Bigr].
\end{aligned}
\tag{7}
\]
Use (6a)--(6b) for the entire last line, in the original Majorana
dictionary. The magnetic mark in the first line is its complete
original two-step operator; it is not replaced by a multiplier at a
boundary. Equivalently its unchanged full kernel is
(v F_m^can)^(1/2) K v F_m^can[sum_x chi_a^B(x)] K (v F_m^can)^(1/2).

Formula (7), together with (6a)--(6b), provides the exact blocking
before the following cancellation. Expanding its actual kernel and applying the inherited
orientation identity [1, (4)] returns exactly the covariant endpoint
sum, the covariant endpoint difference and the magnetic complement of
[1, (9)]. In particular the two long orders have not been identified.
The complete density/source, with its Pfaffian-saturating coefficients,
remains in T squared and in its boundary source rows.

The entire operator (7) is, more sharply, exactly
\[
\begin{aligned}
&\left(1-\frac{I_2(\beta)}{I_1(\beta)}\right)T_{\chi_a^B}\\
&-\frac12\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
(vF_m^{\mathrm{can}})^{1/2}
\operatorname{tr}_{\mathbf2}\Bigl[T_j\Bigl\{
[U_e,K]\,vF_m^{\mathrm{can}}[\lambda_b^j(x)]\,[K,U_e^{-1}]\\
&\hspace{45mm}-[U_b^{-1},K]\,
vF_m^{\mathrm{can}}[\lambda_b^j(x)]\,[K,U_b]
\Bigr\}\Bigr](vF_m^{\mathrm{can}})^{1/2}.
\end{aligned}
\tag{7a}
\]
The brackets are ordinary operator commutators, in the displayed
orders. Their source coefficient is still the full original source.
To check the cancellation without any source matching calculation,
expand just the two commutator products. Their kernels have factors
\[
\begin{aligned}
&(U_e-W_e)(V_e^{-1}-W_e^{-1})
 =U_eV_e^{-1}-U_eW_e^{-1}-W_eV_e^{-1}+I,\\
&(U_b^{-1}-W_b^{-1})(V_b-W_b)
 =U_b^{-1}V_b-U_b^{-1}W_b-W_b^{-1}V_b+I.
\end{aligned}
\tag{7b}
\]
They multiply the unchanged K(U,W) v(W) F_m^can[lambda](W) K(W,V)
under its full intermediate integral. Taking the trace against T_j
kills only the scalar identity. Inversion of the three outgoing
SU(2) products reverses their T_j traces. The outgoing coefficient
in (7a) is therefore plus one-half of the long trace minus both
adjacent traces; the incoming coefficient is the same original
long-minus-adjacent expression in its distinct order. These are
precisely E minus the original negative long mark in (7).

The multiplication density commutes with each fundamental link, so
\[
\begin{aligned}
[U_e,T]&=(vF_m^{\mathrm{can}})^{1/2}
[U_e,K](vF_m^{\mathrm{can}})^{1/2},\\
[U_e,T][T,U_e^{-1}]&=(vF_m^{\mathrm{can}})^{1/2}
[U_e,K](vF_m^{\mathrm{can}})[K,U_e^{-1}]
(vF_m^{\mathrm{can}})^{1/2}.
\end{aligned}
\tag{7c}
\]
For every original annihilator constituent the full two-commutator part
of (7a) consequently becomes
\[
\begin{aligned}
-\frac12&(vF_m^{\mathrm{can}})^{1/2}c_b^j(x)
(vF_m^{\mathrm{can}})^{-1/2}\operatorname{tr}_{\mathbf2}\Bigl[
T_j\Bigl\{
[U_e,T][T,U_e^{-1}]-[U_b^{-1},T][T,U_b]
\Bigr\}\Bigr].
\end{aligned}
\tag{7d}
\]
For its original creator constituent it is
\[
\begin{aligned}
-\frac12&\operatorname{tr}_{\mathbf2}\Bigl[
T_j\Bigl\{
[U_e,T][T,U_e^{-1}]-[U_b^{-1},T][T,U_b]
\Bigr\}\Bigr]
(vF_m^{\mathrm{can}})^{-1/2}c_b^{j\dagger}(x)
(vF_m^{\mathrm{can}})^{1/2}.
\end{aligned}
\tag{7e}
\]
Apply the unchanged original four-spinor dictionary and all the sums
and Clifford factors of (7a) to (7d)--(7e), and retain its first-line
magnetic complement. This is the promised factorization of the entire
linked mark. It is not the assertion that the two coherent orders can
be exchanged.

The two orientation factors are related, but not equal:
\[
\begin{aligned}
[U_e^{-1},T][T,U_e]
 &=U_e^{-1}[U_e,T][T,U_e^{-1}]U_e,\\
[U_e,T][T,U_e^{-1}]
 &=(U_eTU_e^{-1}-T)^2\ge0.
\end{aligned}
\tag{7f}
\]
Both statements are on the complete auxiliary-color/kinematic space.
The positive square in (7f) precedes the original T_j trace, the
source row, the Clifford contractions and the signed thermal pairing;
it supplies no positivity for that pairing. After reindexing an
incoming endpoint to its positive bond, (7f) involves transport by the
**boundary** link. It must not be substituted for the central W_e
transport of the original covariant endpoint sum and difference.
Their equality is the full integrated identity (7a), not a freezing
of that central link.

Thus the factorization removes the first-order curvature difference
from the complete linked expression. It does not remove the middle
fermion density, or the full force generated by differentiating it.

For completeness the electric primitive has a compatible exact
two-step form. Use the original D_i^j=L_e^j+R_b^j. The two coherent
orders of that primitive are, respectively,
\[
\begin{aligned}
\frac1\beta&(vF_m^{\mathrm{can}})^{1/2}c_b^j(x)
(vF_m^{\mathrm{can}})^{-1/2}\Bigl[
(vF_m^{\mathrm{can}})^{1/2}D_i^j
(vF_m^{\mathrm{can}})^{-1/2}T^2\\
&\hspace{48mm}+T^2(vF_m^{\mathrm{can}})^{-1/2}D_i^j
(vF_m^{\mathrm{can}})^{1/2}\Bigr],\\[1mm]
\frac1\beta&\Bigl[
(vF_m^{\mathrm{can}})^{1/2}D_i^j
(vF_m^{\mathrm{can}})^{-1/2}T^2
+T^2(vF_m^{\mathrm{can}})^{-1/2}D_i^j
(vF_m^{\mathrm{can}})^{1/2}\Bigr]\\
&\hspace{24mm}\times(vF_m^{\mathrm{can}})^{-1/2}c_b^{j\dagger}(x)
(vF_m^{\mathrm{can}})^{1/2}.
\end{aligned}
\tag{8}
\]
These follow from the original K{D_i^j,v F_m^can[lambda]}K primitive
using [D_i^j,K]=0 and [D_i^j,c_b^j(x)]=0. All original contractions
are performed after the two complete coherent orders are assembled.
The derivative is never moved through the source row in (8).

The two connection operators obey, as differential operators on the
smooth complete gauge/Fock domain,
\[
\begin{aligned}
(vF_m^{\mathrm{can}})^{1/2}D_i^j(vF_m^{\mathrm{can}})^{-1/2}
&=D_i^j-
\bigl(D_i^j(vF_m^{\mathrm{can}})^{1/2}\bigr)
(vF_m^{\mathrm{can}})^{-1/2},\\
(vF_m^{\mathrm{can}})^{-1/2}D_i^j(vF_m^{\mathrm{can}})^{1/2}
&=D_i^j+
(vF_m^{\mathrm{can}})^{-1/2}
\bigl(D_i^j(vF_m^{\mathrm{can}})^{1/2}\bigr).
\end{aligned}
\tag{9}
\]
The brackets around a differentiated density in (9) mean its
multiplication derivative, not an additional differential composition.
Their signs and order are different.

The sum of the two multiplication connections is fixed by the
complete force identity, without factoring a joint Berezin source:
\[
\begin{aligned}
&(vF_m^{\mathrm{can}})^{-1/2}
\bigl(D_i^j(vF_m^{\mathrm{can}})^{1/2}\bigr)
+\bigl(D_i^j(vF_m^{\mathrm{can}})^{1/2}\bigr)
(vF_m^{\mathrm{can}})^{-1/2}\\
&=(vF_m^{\mathrm{can}})^{-1/2}
\bigl(D_i^j(vF_m^{\mathrm{can}})\bigr)
(vF_m^{\mathrm{can}})^{-1/2}\\
&=-(vF_m^{\mathrm{can}})^{-1/2}vF_m^{\mathrm{can}}\!\left[
\beta D_i^j\sum_{p\ \mathrm{spatial}}
\left(1-\frac12\operatorname{tr}_{\mathbf2}W_p\right)
+\frac12\lambda^TC(D_i^jD_W(m))\lambda
\right](vF_m^{\mathrm{can}})^{-1/2}.
\end{aligned}
\tag{10}
\]
The first equality is the differentiated square identity with its
two distinct orders. Equivalently the multiplication operator on the
left is the difference of the full connection operators
(v F_m^can)^(-1/2) D_i^j (v F_m^can)^(1/2) minus
(v F_m^can)^(1/2) D_i^j (v F_m^can)^(-1/2); it is not the sum of
their oppositely signed corrections in (9).
The second is the inherited full-density source
derivative [5, (3)--(5)] with no inserted linear source. In (8), its
bare-row multiplication reconstructs the inherited joint cubic source,
and pairing with the opposite original current retains the four-gluino
term. It does not replace that joint source by products of separately
mapped linear fields. No connection in (9) has been set to zero.

## 4. Original arcs, domains, and the precise comparison still needed

At every fixed original N, m, beta, the full multiplication density is
smooth and strictly positive on the compact gauge configuration space.
Its inverse half power and multiplication derivatives are bounded.
All derivatives of the full Wilson K kernel are smooth. Equations
(5)--(8) consequently have bounded smoothing closures on the entire
kinematic space, before their complete gauge-invariant contractions.
All original representations and all 2^(6N^3) occupations remain.
No inverse power of the thermal T is used. The individual charged
rows are not asserted to preserve the physical subspace.

Insert the **entire** operator (7a), using (7d)--(7e) together,
between exactly T^((t-2)/2) on the left and T^((N-t-2)/2) on the right.
Its signed real pairing with the complete original current is unchanged
by the blocking identities. The denominator remains
\[
N^3 Z_Nc_2(t)=\sum_a\left\|
T^{(t-2)/2}(T_{\chi_a^E}+T_{\chi_a^B})
T^{(N-t-2)/2}\right\|_2^2>0.
\tag{11}
\]
The two original conjugate source placements are averaged with their
factor one half. In trace form their unchanged integer arc powers are
t-2 and N-t-2, including every odd admitted period. Neither boundary
row from (3) nor link multiplier from (6) is moved across those arcs.
All electric/magnetic interference remains in this complete pairing.

There is an exact weak form which requires no cycling of a charged
operator through a physical trace. The Hilbert--Schmidt inner product
in the next two displays sums complete physical inputs and full
kinematic outputs, including both auxiliary fundamental entries.
All original operators acting trivially on that auxiliary index are
understood to carry its identity. For one outgoing annihilator
primitive, the adjoint of its left column factor gives
\[
\begin{aligned}
&\left\langle
\left[T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}\right]\otimes I_2,
T^{(t-2)/2}(vF_m^{\mathrm{can}})^{1/2}c_b^j(x)
(vF_m^{\mathrm{can}})^{-1/2}T_j
[U_e,T][T,U_e^{-1}]T^{(N-t-2)/2}
\right\rangle_2\\
&=\left\langle
[T,U_e^{-1}]T_j^\dagger
(vF_m^{\mathrm{can}})^{-1/2}c_b^{j\dagger}(x)
(vF_m^{\mathrm{can}})^{1/2}
T^{t-2}T_{\chi_a}T^{(N-t-2)/2},
[T,U_e^{-1}]T^{(N-t-2)/2}
\right\rangle_2 .
\end{aligned}
\tag{12}
\]
For the creator order the corresponding equality is
\[
\begin{aligned}
&\left\langle
\left[T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}\right]\otimes I_2,
T^{(t-2)/2}T_j[U_e,T][T,U_e^{-1}]
(vF_m^{\mathrm{can}})^{-1/2}c_b^{j\dagger}(x)
(vF_m^{\mathrm{can}})^{1/2}T^{(N-t-2)/2}
\right\rangle_2\\
&=\left\langle
[T,U_e^{-1}]T_j^\dagger T^{t-2}
T_{\chi_a}T^{(N-t-2)/2},
[T,U_e^{-1}](vF_m^{\mathrm{can}})^{-1/2}c_b^{j\dagger}(x)
(vF_m^{\mathrm{can}})^{1/2}T^{(N-t-2)/2}
\right\rangle_2 .
\end{aligned}
\tag{13}
\]
The incoming orientation replaces U_e by U_b^(-1), with its original
sign in (7a). In (12)--(13) the first column always contains the
complete T_chi_a=T_chi_a^E+T_chi_a^B. The proof is simply taking the
adjoint of the displayed left factor in a Hilbert--Schmidt inner
product; it uses neither cyclicity of a physically restricted trace
nor motion of a charged factor through a thermal arc. The exponent
t-2 in the first column is the sum of the two original half exponents,
not a replacement of either thermal separation.

The auxiliary trace identity introduces no extra scalar factor in
(12)--(13). If the norm of the first left-hand column alone were taken,
its squared norm would be twice the corresponding original-current
squared norm because both fundamental entries are present.

Positivity of the square in (7f) and boundedness of the rows (4) do not
sign this mixed pairing. Even after the exact first-order cancellation,
the two link commutators in (7d)--(7e) act inside a source mark, rather
than on the already formed complete-current column of (11). The
magnetic source is also still an integrated two-step mark. Moving one
commutator toward the opposite current produces additional commutators
with the thermal arc factors and the T_j color insertion; the latter does not commute
with U_e. No transfer through an original arc is free.

The inherited positive-cut moment bounds therefore cannot be applied
to both factors just by (7f). In (12) the second column is an unmarked
transfer column, and in (13) it has a bare additional canonical source;
neither is the original complete-current column. A separate comparison
must control those remaining columns in the signed combination,
together with the magnetic complement, at the actual denominator (11).
Replacing it by an unmarked thermal trace would introduce the still
uncontrolled unmarked/current ratio. We make no such replacement.
The source connections (9)--(10) identify the complete force that
would reappear in a differentiated treatment; they remain exact.

The reduction applies at beta_N=4 log N without a coupling average.
It changes neither the scalar subtraction already controlled in PR 214
nor the original target. No small bound for (7), numerator sign,
admissible masses, residual limit, or scoring leaf is proved here.

## 5. Finite checks and immutable sources

The companion checker uses exact rational arithmetic on auxiliary
finite gauge matrices and the **complete six-mode, 64-occupation**
Fock algebra. The positive, gauge-dependent Gaussian densities do
not commute with the gauge convolution or the bare canonical rows.
It checks both coherent source orders, both boundary link orientations,
the two density connections and the two-defect factorization of the
full linked operator. A separate noncommuting four-output matrix
fixture checks the unchanged signed trace placement with both integer
thermal arcs and magnetic interference.
Negative controls detect replacing the actual T squared by bare K
squared and deleting the density connections. These fixtures are
algebra checks, not a finite gauge approximation to the original
Wilson integral or a proof of its missing estimate.

All paths below are relative to n1/research/cliff40_20261126/15 at
the immutable input, except the explicitly stated complete path.

1. b08_linked_native_20261129/orientation/complementary_orientation_current_completion.md,
   (4), (9)--(12): linked operator, both orientations and actual pairing.
2. n1/research/intrinsic_covariance_20261125/local_mass_sources.md,
   (18): complete canonical source normalization and dictionary.
3. b08_ordered_current_20261129/thermal/inputs/source_transfer_theorem.md,
   (8), (16), (21)--(23): full source orders, bounded half conjugation,
   physical sewing and temporal holonomy.
4. b08_connected_ward_20261129/haar/native_ordered_kernel_pairing.md,
   (8), (10)--(12): native kernel, electric and long marks.
5. b08_native_transport_20261129/physical/native_signed_force_pairing.md,
   (3)--(5) and section 6: complete density force and its original cut.
6. b08_current_transport_20261129/exact_kinetic_placement.md,
   (3)--(6), (11)--(14): prior polar/source transport, retained here
   as input rather than claimed again.

Signed: ChatGPT, GPT-6 Astra Pro, /root/multibond_transfer.
