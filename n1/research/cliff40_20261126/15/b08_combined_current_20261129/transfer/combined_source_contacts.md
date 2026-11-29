# Complete central source and its density contacts at the original cut

This calculation starts from PR 216, commit
`81a376f2a912e78a72fd602c28aadc750c7754f8`, specifically
`b08_multibond_linked_20261129/transfer/whole_linked_two_step_transfer.md`,
(7a)--(7e). Its two-commutator factorization is an input. The present
result is an exact central-source reduction of the whole signed pairing,
and an explicit identification of the contacts required to transport the
two ordered boundary rows into that central source. It proves no small
current-relative estimate and earns no additional scored leaf.

## 1. The entire four-spinor source can remain between the commutators

Keep the original domain
\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
|m|\le1/2592,\qquad \beta_N=4\log N,
\]
and the original potential-centered transfer
\[
T=(vF_m^{\mathrm{can}})^{1/2}K(vF_m^{\mathrm{can}})^{1/2}.
\]
Here `T` acts on the complete gauge/Fock space inside every charged
factor. Only the final gauge-invariant contraction is evaluated on the
original physical space. The source map, its canonical normalization,
and its original four-spinor dictionary are those of the pinned source
theorem [2, (8)] and canonical normalization [3, (18)]. In particular its
upper and lower coherent constituents are not identified with each
other.

The whole linked mark is exactly
\[
\begin{aligned}
&\left(1-\frac{I_2(\beta)}{I_1(\beta)}\right)T_{\chi_a^B}
\\
&\quad-\frac12\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
\operatorname{tr}_{\mathbf2}\Bigl[T_j\Bigl\{
[U_e,T](vF_m^{\mathrm{can}})^{-1/2}
vF_m^{\mathrm{can}}[\lambda_b^j(x)]
(vF_m^{\mathrm{can}})^{-1/2}[T,U_e^{-1}]
\\[-1mm]
&\hspace{58mm}-[U_b^{-1},T](vF_m^{\mathrm{can}})^{-1/2}
vF_m^{\mathrm{can}}[\lambda_b^j(x)]
(vF_m^{\mathrm{can}})^{-1/2}[T,U_b]
\Bigr\}\Bigr].
\end{aligned}
\tag{1}
\]
As in the input, the bond subscripts mean `e=(x,i)` and
`b=(x-e_i,i)`; a spinor subscript `b` continues to label the original
source spinor. The auxiliary trace retains both fundamental entries.
The magnetic operator in (1) is the complete two-step magnetic source,
including its full density. All incoming signs and Clifford coefficients
are unchanged.

Indeed, since link multiplication commutes with the multiplication
density,
\[
\begin{aligned}
&[U_e,T](vF_m^{\mathrm{can}})^{-1/2}
vF_m^{\mathrm{can}}[\lambda_b^j(x)]
(vF_m^{\mathrm{can}})^{-1/2}[T,U_e^{-1}]
\\
&\quad=(vF_m^{\mathrm{can}})^{1/2}[U_e,K]
vF_m^{\mathrm{can}}[\lambda_b^j(x)]
[K,U_e^{-1}](vF_m^{\mathrm{can}})^{1/2}.
\end{aligned}
\tag{2}
\]
The same multiplication proves the incoming identity with
`U_e` replaced by `U_b^{-1}`. Equation (2) is the original full
source, not a product of independently mapped Grassmann fields. It
includes every Pfaffian-saturating coefficient. No inverse power of
the thermal transfer is introduced.

## 2. The central source is not either transported boundary row

For each original canonical row, the actual central annihilator and
creator constituents of (1) are, respectively,
\[
\begin{aligned}
&(vF_m^{\mathrm{can}})^{-1/2}
v c_b^j(x)F_m^{\mathrm{can}}
(vF_m^{\mathrm{can}})^{-1/2}
=(vF_m^{\mathrm{can}})^{-1/2}c_b^j(x)
(vF_m^{\mathrm{can}})^{1/2},
\\
&(vF_m^{\mathrm{can}})^{-1/2}
v F_m^{\mathrm{can}}c_b^{j\dagger}(x)
(vF_m^{\mathrm{can}})^{-1/2}
=(vF_m^{\mathrm{can}})^{1/2}c_b^{j\dagger}(x)
(vF_m^{\mathrm{can}})^{-1/2}.
\end{aligned}
\tag{3}
\]
They have the opposite half conjugations from the boundary rows of
PR 216, (3). Their exact differences from those boundary rows are
\[
\begin{aligned}
&(vF_m^{\mathrm{can}})^{-1/2}c_b^j(x)
(vF_m^{\mathrm{can}})^{1/2}
\\
&\quad=(vF_m^{\mathrm{can}})^{1/2}c_b^j(x)
(vF_m^{\mathrm{can}})^{-1/2}
+(vF_m^{\mathrm{can}})^{-1/2}
[c_b^j(x),vF_m^{\mathrm{can}}]
(vF_m^{\mathrm{can}})^{-1/2},
\\[1mm]
&(vF_m^{\mathrm{can}})^{1/2}c_b^{j\dagger}(x)
(vF_m^{\mathrm{can}})^{-1/2}
\\
&\quad=(vF_m^{\mathrm{can}})^{-1/2}c_b^{j\dagger}(x)
(vF_m^{\mathrm{can}})^{1/2}
+(vF_m^{\mathrm{can}})^{-1/2}
[vF_m^{\mathrm{can}},c_b^{j\dagger}(x)]
(vF_m^{\mathrm{can}})^{-1/2}.
\end{aligned}
\tag{4}
\]
The brackets in (4) are ordinary operator commutators with the even
complete density. They are not anticommutators and are not set to zero.
Multiplying out the two adjacent density half powers proves both
equalities without an expansion of the spinor or of the full source.

The corresponding exact transfer defects are
\[
\begin{aligned}
&[(vF_m^{\mathrm{can}})^{1/2}c_b^j(x)
(vF_m^{\mathrm{can}})^{-1/2},T]
\\
&\quad=(vF_m^{\mathrm{can}})^{1/2}K
[c_b^j(x),vF_m^{\mathrm{can}}]
(vF_m^{\mathrm{can}})^{-1/2},
\\
&[T,(vF_m^{\mathrm{can}})^{-1/2}c_b^{j\dagger}(x)
(vF_m^{\mathrm{can}})^{1/2}]
\\
&\quad=(vF_m^{\mathrm{can}})^{-1/2}
[vF_m^{\mathrm{can}},c_b^{j\dagger}(x)]K
(vF_m^{\mathrm{can}})^{1/2}.
\end{aligned}
\tag{5}
\]
Here the bare canonical rows commute with `K`, but not with the density
or with `T`. This distinction is exactly what (5) records.

## 3. Both ordered contributions, including both orientations

For an annihilator constituent, the boundary expression in PR 216 is
exactly the sum of the following central boundary-row expression and
its full density contact:
\[
\begin{aligned}
&(vF_m^{\mathrm{can}})^{1/2}c_b^j(x)
(vF_m^{\mathrm{can}})^{-1/2}
\operatorname{tr}_{\mathbf2}\Bigl[T_j\Bigl\{
[U_e,T][T,U_e^{-1}]-[U_b^{-1},T][T,U_b]
\Bigr\}\Bigr]
\\
&=\operatorname{tr}_{\mathbf2}\Bigl[T_j\Bigl\{
[U_e,T](vF_m^{\mathrm{can}})^{1/2}c_b^j(x)
(vF_m^{\mathrm{can}})^{-1/2}[T,U_e^{-1}]
\\
&\hspace{22mm}-[U_b^{-1},T](vF_m^{\mathrm{can}})^{1/2}c_b^j(x)
(vF_m^{\mathrm{can}})^{-1/2}[T,U_b]
\\
&\hspace{22mm}+(vF_m^{\mathrm{can}})^{1/2}[U_e,K]
[c_b^j(x),vF_m^{\mathrm{can}}]
[K,U_e^{-1}](vF_m^{\mathrm{can}})^{1/2}
\\
&\hspace{22mm}-(vF_m^{\mathrm{can}})^{1/2}[U_b^{-1},K]
[c_b^j(x),vF_m^{\mathrm{can}}]
[K,U_b](vF_m^{\mathrm{can}})^{1/2}
\Bigr\}\Bigr].
\end{aligned}
\tag{6}
\]
For the creator constituent, the exact equality is
\[
\begin{aligned}
&\operatorname{tr}_{\mathbf2}\Bigl[T_j\Bigl\{
[U_e,T][T,U_e^{-1}]-[U_b^{-1},T][T,U_b]
\Bigr\}\Bigr]
(vF_m^{\mathrm{can}})^{-1/2}c_b^{j\dagger}(x)
(vF_m^{\mathrm{can}})^{1/2}
\\
&=\operatorname{tr}_{\mathbf2}\Bigl[T_j\Bigl\{
[U_e,T](vF_m^{\mathrm{can}})^{-1/2}c_b^{j\dagger}(x)
(vF_m^{\mathrm{can}})^{1/2}[T,U_e^{-1}]
\\
&\hspace{22mm}-[U_b^{-1},T](vF_m^{\mathrm{can}})^{-1/2}c_b^{j\dagger}(x)
(vF_m^{\mathrm{can}})^{1/2}[T,U_b]
\\
&\hspace{22mm}+(vF_m^{\mathrm{can}})^{1/2}[U_e,K]
[vF_m^{\mathrm{can}},c_b^{j\dagger}(x)]
[K,U_e^{-1}](vF_m^{\mathrm{can}})^{1/2}
\\
&\hspace{22mm}-(vF_m^{\mathrm{can}})^{1/2}[U_b^{-1},K]
[vF_m^{\mathrm{can}},c_b^{j\dagger}(x)]
[K,U_b](vF_m^{\mathrm{can}})^{1/2}
\Bigr\}\Bigr].
\end{aligned}
\tag{7}
\]
Equations (6)--(7) follow by inserting (4) into the true central
source (3). Alternatively (5) and the Jacobi identity move the source
once across the left or right transfer commutator. In either proof
`T_j` remains at the displayed place in the auxiliary trace. It is
not commuted through a link or a link commutator.

The original Majorana dictionary is applied linearly to these two
constituent identities, with its original antisymmetric two-spinor
tensor, signs and Clifford contraction. Equations (6) and (7) are not
added as if a fixed original four-spinor row were an annihilator plus
its adjoint. Each retains its specified coherent source order.

## 4. The complete signed comparison after physical integration

The resulting original-cut ratio, with the whole central source left
unexpanded, is exactly
\[
\begin{aligned}
\frac{1}{N^3Z_Nc_2(t)}\operatorname{Re}\sum_a
\Biggl\langle
&T^{(t-2)/2}(T_{\chi_a^E}+T_{\chi_a^B})T^{(N-t-2)/2},
\\
&T^{(t-2)/2}\Biggl[
\left(1-\frac{I_2(\beta)}{I_1(\beta)}\right)T_{\chi_a^B}
\\
&\quad-\frac12\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
\operatorname{tr}_{\mathbf2}\Bigl[T_j\Bigl\{
[U_e,T](vF_m^{\mathrm{can}})^{-1/2}
vF_m^{\mathrm{can}}[\lambda_b^j(x)]
(vF_m^{\mathrm{can}})^{-1/2}[T,U_e^{-1}]
\\
&\hspace{29mm}-[U_b^{-1},T](vF_m^{\mathrm{can}})^{-1/2}
vF_m^{\mathrm{can}}[\lambda_b^j(x)]
(vF_m^{\mathrm{can}})^{-1/2}[T,U_b]
\Bigr\}\Bigr]
\Biggr]T^{(N-t-2)/2}
\Biggr\rangle_2 .
\end{aligned}
\tag{8}
\]
The real part means exactly one half of this Hilbert--Schmidt pairing
plus its conjugate pairing. Thus both original conjugate thermal
placements are retained, with their original factor one half. In trace
form the two integer arcs are `t-2` and `N-t-2`, including odd admitted
periods. This rewriting uses no cyclic motion of an individual charged
factor through a physical trace.

The complete source in (8), under its unchanged canonical dictionary,
is the sum specified in (4). Consequently (8) is exactly the sum of:
the full magnetic-complement pairing, the central boundary-row pairing
from the first two lines on the right of each of (6)--(7), and both full
density-contact pairings from their last two lines. Every one is
paired with the **same** displayed electric-plus-magnetic current and
the **same** two arcs. This is a linear decomposition of one signed
integral; no absolute values are taken term by term.

Its denominator is precisely
\[
N^3Z_Nc_2(t)=\sum_a\left\|
T^{(t-2)/2}(T_{\chi_a^E}+T_{\chi_a^B})T^{(N-t-2)/2}
\right\|_2^2>0.
\tag{9}
\]
In particular the electric/magnetic cross pairings are present in
both (8) and (9). Neither is replaced by an unmarked trace or a sum of
separate electric and magnetic norms.

The companion physical reduction [4, (4)--(9a)] inserts the exact
original gauge averages into these complete products. In the original
boundary order the two link commutators join the physical, fundamental
endpoint-pair, and adjoint-return transfer sectors. Equation (5)
specifies the exact defect in trying to identify transfer evolution
before and after the source changes the return sector. In the central
form, [4, (9a)] places the same exact fundamental endpoint-pair gauge
filter on each side of the complete normalized source, after the
original physical input and output are taken. Thus the central source
remains between two charged transfers. The gauge averages do not
delete it. Its correct normalization introduces no additional
remainder; the contacts in (4) are required only if that normalized
source is replaced by the boundary rows used in (6)--(7).

The inherited same-current gauge moments act on the complete current
column in (9). Applying them to (8) still requires a signed comparison
of the **entire** central-source insertion with that current column,
or equivalently a comparison of the combined boundary-row and density
contacts in (6)--(7), together with the magnetic complement. The exact
canonical anticommutation relations and positivity of the even density
do not remove its ordinary commutators with a canonical row. Their
nonvanishing in the finite checks is an algebraic obstruction to
discarding them, not a counterexample to the physical Wilson estimate.

No cancellation of the contacts against the magnetic complement, or
bound for their signed complete pairing after all original gauge
integrations, is proved here. The previously matched gauge force and
joint cubic/four-gluino source remain inside the unchanged complete
density and its Ward derivative. Equations (4)--(7) do not factor those
joint sources, rederive their matching, or set them to zero. The
commutators in (4) themselves concern source ordering; they are not a
new identification of a gauge-force insertion.

All formulas hold directly at `beta_N=4 log N`. No coupling average is
used. The already controlled scalar full-current subtraction is an
inherited separate term and is not a bound for (8).

## 5. Exact checks and remaining claim

`verify_combined_source_contacts.py` contains two exact check groups.
The first retains all six canonical modes and all 64 occupations of
one finite Fock fixture, three gauge configurations, a strictly
positive Gaussian multiplication density, both source orders and both
bond orientations. It verifies the canonical anticommutation relations,
(4)--(7), the nonzero full density contacts, and the failure caused by
moving the color generator through a link.

The second checks the complete signed pairing identities with original
integer arc pairs `(10,22)` and `(11,24)`, corresponding to periods 36
and 39. Each coherent order uses the corresponding full electric plus
magnetic fixture current, and both have nonzero signed contact errors
if those contacts are omitted. Its electric/magnetic interference is
nonzero. All 32 spectator occupations are included, giving the full
64-state Fock trace. Shifting the cut is also detected.

These are exact finite matrix and source-order checks. Their three
gauge configurations are not the original Haar integral, and their
finite Gaussian density is not a numerical evaluation of the original
Wilson density. They check the identities and invalid omissions only.
No full interacting period-36 integral was executed. The pointwise
signed current-relative estimate, numerator signs, admissible tuning
and residual limit remain open. The reviewed score remains `40.44`.

### Immutable inputs

1. PR 216, commit `81a376f2a912e78a72fd602c28aadc750c7754f8`,
   `b08_multibond_linked_20261129/transfer/whole_linked_two_step_transfer.md`,
   (2)--(4), (7a)--(7e), (11)--(13).
2. At that input commit,
   `b08_ordered_current_20261129/thermal/inputs/source_transfer_theorem.md`,
   (8), (16), (21)--(23): ordered sources, complete half conjugation,
   gauge averaging and thermal sewing.
3. At that input commit,
   `n1/research/intrinsic_covariance_20261125/local_mass_sources.md`,
   (18): original canonical source normalization. This is an inherited
   source definition, not a modification of PR 215 or its mass work.
4. This packet's `physical/complete_physical_charge_blocks.md`,
   (4)--(9a): exact original physical gauge averages and charged transfer
   blocks, retaining both orientations and source orders.

Attribution: the mathematical reduction and finite checks were written
by ChatGPT, GPT-6 Astra Pro, agent `/root/combined_transfer`, for the
human operator Li Botao. No external referee or formal proof certificate
is claimed.
