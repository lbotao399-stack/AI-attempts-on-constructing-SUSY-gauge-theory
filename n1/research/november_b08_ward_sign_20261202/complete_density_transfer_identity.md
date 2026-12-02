# Complete-density transfer identities for the original electric current

2 December 2026. Task `cliff40-16`, Issue 150, Wilson–Majorana B08.3.3.
Human operator: Li Botao. Author: ChatGPT GPT-6 Astra Pro,
`/root/actual_signed_face`. The coordinating `/root` contributed the
two-arc Sylvester contraction and the ordered annihilation identity;
`/root/uniform_lower_face` contributed the mass-shifted relation, the
native spin dictionary, and the heavy-electric residual formulas.
Those contributions are authorship, not independent review.
Distinct review is recorded separately.

**Proved scope.** The complete original electric mark has an exact
one-step identity which combines the derivative of the Wilson density
and the derivative of the full Majorana density before any thermal
estimate. It gives an actual two-arc norm bound with coefficient
`1/(1+m)`, equal to `2` at `m=-1/2`, and an exact neighboring-clock
formula for the complete heavy electric residual. Every spatial
Wilson/pairing term and both coherent orders remain. No smallness of
that spatial remainder, reader-slope sign, or negative original Ward
numerator is proved.

## 1. Inherited notation, normalization, and inputs

All operators below retain the source notation and normalization.
`D` is one of the original skew Haar derivatives
`D_i^a(x)=L_(x,i)^a+R_(x-i,i)^a`; parentheses such as `D(vF_kappa)`
mean the derivative of a multiplication coefficient, whereas
`M_g D M_g^(-1)` means the full ordered differential composition.
The incoming plus sign is the electric-current convention, not the
outward Gauss sum. Keep the full `6 N^3` canonical annihilators `c`,
their complete Fock space, the original scalar spatial weight `v`, and

\[
 M_g=(vF_\kappa)^{1/2},\qquad
 T=(2\kappa)^{-6N^3}M_gKM_g,\qquad
 \kappa=\frac1{2(m+4)},\quad m>-1.
 \tag{1}
\]

Here `K` is the entire positive Wilson convolution. In particular
`[D,K]=0` and `[c,K]=0` on smooth full-Fock gauge sections. There is
no physical projection between individually charged factors.

The [full source theorem][source], equations (3), (8), and (9), and
the [original temporal-clover identity][clover], equations (3)–(5),
give, in the canonical gluino normalization,

\[
 F_\kappa[\lambda]
 =\binom{\epsilon(F_\kappa c^\dagger)^T}{cF_\kappa},\qquad
 T_{\chi^E}=\frac1\beta T
 \sum_{x,i,a}\gamma_0\gamma_i
 F_\kappa^{-1/2}\{D_i^a(x),F_\kappa[\lambda^a(x)]\}
 F_\kappa^{-1/2}T.
 \tag{2}
\]

The transpose in (2) turns the creator row into its two-spinor column;
it does not reverse Fock-operator order. The source map includes
coincident contacts and is not an algebra homomorphism.

The concurrent [canonical connection theorem][connection], equations
(1)–(7), supplies the full factor and the two ordered electric
primitives. Its connection and curvature bounds are prior results,
not new claims here. In its inherited notation,

\[
\begin{split}
 B_m&=(m+4)I-\frac12\sum_i(T_i+T_i^\dagger)=(1+m)I+W_s,\\
 A_{\rm can}&=\frac{i}{2}\sum_i(\epsilon\sigma_i)(T_i-T_i^\dagger),\\
 F_\kappa&=(2\kappa)^{6N^3}
 e^{-c^TA_{\rm can}c/2}\det B_m\,\Gamma(B_m^{-1})
 e^{-c^\dagger A_{\rm can}^\dagger(c^\dagger)^T/2}.
\end{split}
\tag{3}
\]

This is the exact change already used in the source; no new source or
vacuum normalization is made. `B_m` is real symmetric and
`A_can^T=-A_can` on the entire one-particle space.

The November donor [Calibration.lean][calibration],
`SourceRead.TaperHol.test` (lines 98–105) and `Calibration.Transported`
(lines 167–171), keeps the marked density on the same run and tests
its ratio with the same unmarked density. The present supplier keeps
precisely that discipline at the original Wilson–Majorana slice.
It does not import a QCD critical-mass theorem or infer a Majorana
normalization from a determinant square root.

All immutable input bytes, Git-blob identities, and SHA-256 hashes are
listed in `complete_density_transfer_sources.json`. The scientific
sign target is the original reader-weighted equation (23) of the
[concurrent orientation theorem][orientation].

## 2. Complete density derivative and exact Sylvester identity

The commutation with `K` gives the ordered equality

\[
\begin{split}
 (M_gDM_g^{-1})T
 &=(2\kappa)^{-6N^3}M_gDKM_g\\
 &=(2\kappa)^{-6N^3}M_gKDM_g
 =T(M_g^{-1}DM_g).
\end{split}
\tag{4}
\]

Expand the multiplication derivatives without commuting them:

\[
\begin{split}
 M_g^{-1}DM_g&=D+M_g^{-1}(DM_g),\\
 M_gDM_g^{-1}&=D-(DM_g)M_g^{-1},\\
 M_g^{-1}D(vF_\kappa)M_g^{-1}
 &=M_g^{-1}(DM_g)+(DM_g)M_g^{-1}\\
 &=(D\log v)I+F_\kappa^{-1/2}(DF_\kappa)F_\kappa^{-1/2}.
\end{split}
\tag{5}
\]

Here the expression in the third line is the differentiated
coefficient `D(vF_kappa)`, not composition by `D` to its right.
Adding and subtracting the first two lines of (5) in (4) proves

\[
\boxed{
 [M_g^{-1}DM_g+M_gDM_g^{-1},T]
 =\{M_g^{-1}(D(vF_\kappa))M_g^{-1},T\}.}
 \tag{6}
\]

The differential sum on the left is skew symmetric on the smooth
core. It is `2D` plus bounded skew-Hermitian multiplication, so its
closure is skew adjoint. The density derivative on the right is
Hermitian multiplication.
The latter contains both the original spatial Wilson-density force
and every quadratic Majorana-density derivative. The word "force"
below means this complete one-slice expression (5). The original
four-dimensional Ward force also contains temporal plaquette
contributions; it is not identified with (5) alone. Multiplication by the odd
coherent row therefore retains its complete linear and cubic terms.

In an eigenbasis of the entire positive transfer, (6) is exactly

\[
 \bigl[M_g^{-1}(D(vF_\kappa))M_g^{-1}\bigr]_{rs}
 =\frac{\lambda_s-\lambda_r}{\lambda_s+\lambda_r}
 \bigl[M_g^{-1}DM_g+M_gDM_g^{-1}\bigr]_{rs}.
 \tag{7}
\]

The Wilson convolution has strictly positive eigenvalues in every
representation and `M_g` is invertible at each fixed volume and
`m>-1`; hence every transfer eigenvalue in (7) is positive. For any
two nonnegative arc powers for which the forms are Hilbert–Schmidt,
the modulus of the displayed multiplier is at most one. Thus the
two-arc Hilbert–Schmidt norm of the complete density derivative is
bounded by that of the full differential sum. If
`|log(lambda_r/lambda_s)|<=Lambda`, the multiplier is at most
`tanh(Lambda/2)`. These are termwise estimates in the unchanged
ordered-pair sum. No arc is dropped or conjugated through an inverse
transfer. Individually charged `D` uses the full kinematic space;
physical restriction is allowed only after a complete invariant
contraction.

## 3. Exact coherent order of the electric mark

The source theorem gives the normalized annihilator and creator
as the explicit rows `F_kappa^(-1/2)cF_kappa^(1/2)` and
`F_kappa^(1/2)c^dagger F_kappa^(-1/2)`. Direct composition gives

\[
\begin{split}
&M_g^{-1}\{D,c\,vF_\kappa\}M_g^{-1}\\
&\quad=F_\kappa^{-1/2}cF_\kappa^{1/2}
        (M_g^{-1}DM_g+M_gDM_g^{-1}),\\
&M_g^{-1}\{D,vF_\kappa c^\dagger\}M_g^{-1}\\
&\quad=(M_g^{-1}DM_g+M_gDM_g^{-1})
       F_\kappa^{1/2}c^\dagger F_\kappa^{-1/2}.
\end{split}
\tag{8}
\]

For example, the two annihilation terms are exactly
`M_g^(-1)cDM_g` and `M_g^(-1)cM_g^2DM_g^(-1)`.
Factoring the normalized annihilator on their left gives the first
line of (8). The creator calculation retains the reversed order.
The original scalar gauge derivative cancels from the differential
sum, but remains in the density derivative (5).

Since `[D,c]=0`, the following two commutators vanish exactly:

\[
\begin{split}
 [M_g^{-1}DM_g,F_\kappa^{-1/2}cF_\kappa^{1/2}]&=0,\\
 [M_gDM_g^{-1},F_\kappa^{1/2}c^\dagger F_\kappa^{-1/2}]&=0.
\end{split}
\tag{9}
\]

Equations (5), (8), and (9) combine the differentiated density with
the differentiated row. Bounding the latter alone would change (8).

## 4. Full Gaussian one-step intertwining

The full Nambu conjugation matrix in the [source theorem][source],
equations (11)–(13), gives

\[
\begin{split}
 F_\kappa cF_\kappa^{-1}
 &=(B_m+A_{\rm can}^\dagger B_m^{-T}A_{\rm can})c
   +A_{\rm can}^\dagger B_m^{-T}(c^\dagger)^T,\\
 F_\kappa(c^\dagger)^TF_\kappa^{-1}
 &=B_m^{-T}A_{\rm can}c+B_m^{-T}(c^\dagger)^T.
\end{split}
\tag{10}
\]

Insert the second line into the first and use `B_m^T=B_m`:

\[
\begin{split}
 F_\kappa c&=B_mcF_\kappa
             +A_{\rm can}^\dagger F_\kappa(c^\dagger)^T,\\
 (c^\dagger)^TF_\kappa
 &=B_mF_\kappa(c^\dagger)^T-A_{\rm can}cF_\kappa.
\end{split}
\tag{11}
\]

Every exterior degree of the original Gaussian is present. Using
`[c,K]=0` between the two factors of (1), (11) implies

\[
\begin{split}
 T(F_\kappa^{-1/2}cF_\kappa^{1/2})
 &=[B_mF_\kappa^{-1/2}cF_\kappa^{1/2}
   +A_{\rm can}^\dagger F_\kappa^{1/2}(c^\dagger)^TF_\kappa^{-1/2}]T,\\
 (F_\kappa^{1/2}(c^\dagger)^TF_\kappa^{-1/2})T
 &=T[B_mF_\kappa^{1/2}(c^\dagger)^TF_\kappa^{-1/2}
       -A_{\rm can}F_\kappa^{-1/2}cF_\kappa^{1/2}].
\end{split}
\tag{12}
\]

For the first equality one may multiply both sides by `M_g` on the
left and expand `T`: the only nontrivial local step is precisely
the first line of (11). The creator equality follows by the second
line or by adjunction with its exact matrix positions. In particular
no gauge-dependent coefficient is commuted through `K`.

## 5. Mass-shifted odd identity and the complete spatial remainder

Multiply the annihilation equality (12) on the right by
`2M_g^(-1)DM_g`, and use (4). With (5), the result is

\[
\begin{split}
&T(F_\kappa^{-1/2}cF_\kappa^{1/2})
      (M_g^{-1}DM_g+M_gDM_g^{-1})\\
&\quad-(1+m)(F_\kappa^{-1/2}cF_\kappa^{1/2})
      (M_g^{-1}DM_g+M_gDM_g^{-1})T\\
&\quad+T(F_\kappa^{-1/2}cF_\kappa^{1/2})
                M_g^{-1}(D(vF_\kappa))M_g^{-1}\\
&\quad+(1+m)(F_\kappa^{-1/2}cF_\kappa^{1/2})
                M_g^{-1}(D(vF_\kappa))M_g^{-1}T\\
&=[W_sF_\kappa^{-1/2}cF_\kappa^{1/2}
 +A_{\rm can}^\dagger F_\kappa^{1/2}(c^\dagger)^TF_\kappa^{-1/2}]
                      (2M_gDM_g^{-1})T.
\end{split}
\tag{13}
\]

The creator identity is

\[
\begin{split}
&(2M_gDM_g^{-1})
       F_\kappa^{1/2}(c^\dagger)^TF_\kappa^{-1/2}T\\
&=(1+m)T(2M_g^{-1}DM_g)
       F_\kappa^{1/2}(c^\dagger)^TF_\kappa^{-1/2}\\
&\quad+T(2M_g^{-1}DM_g)
 [W_sF_\kappa^{1/2}(c^\dagger)^TF_\kappa^{-1/2}
       -A_{\rm can}F_\kappa^{-1/2}cF_\kappa^{1/2}].
\end{split}
\tag{14}
\]

The complete index content of the annihilation remainder in (13),
for the original electric derivative `D_i^a(x)`, is

\[
\begin{split}
\sum_{y,b,r}\big[&
 (W_s)_{xa s,yb r}F_\kappa^{-1/2}c_{b,r}(y)F_\kappa^{1/2}\\
 &+(A_{\rm can}^\dagger)_{xa s,yb r}
       F_\kappa^{1/2}c_{b,r}^\dagger(y)F_\kappa^{-1/2}\big]
                  (2M_gD_i^a(x)M_g^{-1}).
\end{split}
\tag{15}
\]

All `x,y`, all three `a,b`, both canonical spin entries, and all
three original electric directions are summed as displayed in the
current. The derivative remains rooted at `x,a,i` after the
one-particle matrix acts. Its coefficients are not silently moved
onto `y,b`. The creator remainder has the exact order in (14), with
`2M_g^(-1)D_i^a(x)M_g` on its left. Equations (13)–(15) therefore
retain offsite rows, connection cubics, differentiated coefficients,
and the full spatial Wilson term.

For the annihilation rows, solving (13) in transfer matrix entries
multiplies the electric expression in (8) by

\[
 \frac{(1+m)\lambda_s-\lambda_r}
      {\lambda_r+(1+m)\lambda_s},
 \qquad\text{and (15) by}\qquad
 \frac{\lambda_s}{\lambda_r+(1+m)\lambda_s}.
 \tag{16}
\]

Their sum is exactly the entry of the complete force expression
`(F_kappa^(-1/2)cF_kappa^(1/2)) M_g^(-1)(D(vF_kappa))M_g^(-1)`.
For creators, the corresponding two multipliers are

\[
 \frac{\lambda_s-(1+m)\lambda_r}
      {\lambda_s+(1+m)\lambda_r},
 \qquad
 -\frac{\lambda_r}{\lambda_s+(1+m)\lambda_r}.
 \tag{17}
\]

The force order here is
`M_g^(-1)(D(vF_kappa))M_g^(-1) F_kappa^(1/2)c^dagger F_kappa^(-1/2)`.
The first multiplier in each line has modulus at most one and the
second at most `1/(1+m)`. After the unchanged full color/direction
contraction, the triangle inequality gives the following actual
statement: in the same two-arc Hilbert–Schmidt norm, the complete
force column is at most the complete electric column plus
`1/(1+m)` times the complete spatial column (15) and its creator
partner. At `m=-1/2` that coefficient is exactly `2`.

The proof is multiplication of every ordered-pair square by the
same positive arc weight, followed by the triangle inequality for
the entire four-output vector. It never bounds a separately changed
mark by transporting it through an inverse arc. In the original
normalized current norm, the primitive arc powers are exactly
`t/2` and `(N-t)/2`, because the current mark itself contains the two
outer factors `T` in (2).

## 6. Original spin blocks and exact neighboring-clock residual

The [original transfer convention][slab], equations (2)–(3), is

\[
 \gamma_0=\begin{pmatrix}I&0\\0&-I\end{pmatrix},\quad
 \gamma_i=\begin{pmatrix}0&i\sigma_i\\-i\sigma_i&0\end{pmatrix},\quad
 C=\begin{pmatrix}0&\epsilon\\\epsilon&0\end{pmatrix},\quad
 \lambda=\binom{\epsilon\bar\psi^T}{\psi}.
 \tag{18}
\]

Consequently `gamma_0 gamma_i` has both offdiagonal blocks
`i sigma_i`. The electric `gamma_0=+1` block contains exactly the
annihilation order in (8), contracted with `i sigma_i`; the electric
`gamma_0=-1` block contains exactly the creator order, contracted
with `i sigma_i epsilon`. For a cyclic spatial pair `(i,j,k)`,
`gamma_j gamma_k=diag(i sigma_i,i sigma_i)`, so the magnetic blocks
have the opposite creator/annihilator assignment.

The Weyl frame used in the Gauss-electric packet is related by the
full unitary matrix `(i/sqrt(2)) [[I,I],[I,-I]]`. Its determinant is
one. The frame actually displayed in equation (8) of the concurrent
[four-reader theorem][readers] has the opposite signs on all three
spatial gamma matrices from that Gauss packet. Its conversion from
(18) is instead `(1/sqrt(2)) [[I,-I],[I,I]]`; it sends `gamma_0` to
the offdiagonal temporal matrix, leaves the spatial matrices in
(18) unchanged, and sends `C` to `diag(-epsilon,+epsilon)`. Both
unitaries have determinant one. In each case the new complete
source spinor is the displayed matrix times the native spinor;
gamma matrices transform by unitary conjugation, whereas `C` and
the anti-linear coherent-adjoint matrix transform by the complex
conjugate of that matrix on the left and its adjoint on the right.
Thus `C=-gamma_2 gamma_0` in the actual reader frame and
`C=gamma_2 gamma_0` in the Gauss packet's frame. Both have the same
coherent-adjoint matrix `-C gamma_0`. These are full basis changes with no field removal,
source rescaling, or Pfaffian-orientation change. In particular the
reader weight in Section 7 uses the concurrent reader's own frame.

At `m=-1/2`, multiply the matrix-entry form of (13) by
`lambda_r/2+lambda_s`. This gives the two outer transfer factors
of the marked centered difference. The exact scalar expansions are

\[
\begin{split}
 (\lambda_r-\tfrac12\lambda_s)
 (\tfrac12\lambda_r+\lambda_s)
 &=\tfrac12(\lambda_r^2-\lambda_s^2)
       +\tfrac34\lambda_r\lambda_s,\\
 (\lambda_r+\tfrac12\lambda_s)
 (\tfrac12\lambda_r+\lambda_s)
 &=\tfrac12(\lambda_r^2+\lambda_s^2)
       +\tfrac54\lambda_r\lambda_s.
\end{split}
\tag{19}
\]

Thus for the annihilation block, the coefficient of its electric
expression (8) is the first line of (19), the coefficient of its
complete force expression is the negative of the second line, and
the coefficient of (15) is exactly
`lambda_r lambda_s/2+lambda_s^2`. For the creator block multiply
(14) by `-lambda_r-lambda_s/2`. Indeed
`(lambda_s-lambda_r/2)(-lambda_r-lambda_s/2)` equals
`(lambda_r^2-lambda_s^2)/2-3 lambda_r lambda_s/4`.
Its three coefficients are respectively

\[
 \tfrac12(\lambda_r^2-\lambda_s^2)-\tfrac34\lambda_r\lambda_s,
 \quad-\tfrac12(\lambda_r^2+\lambda_s^2)-\tfrac54\lambda_r\lambda_s,
 \quad-\tfrac12\lambda_r\lambda_s-\lambda_r^2.
 \tag{20}
\]

Equations (19)–(20), contracted by the native matrices in (18) and
divided by the unchanged `beta`, are an exact formula for
`(partial_0^c+3 gamma_0/4)chi^E`. They contain no inverse power of a
transfer eigenvalue: a term `lambda_r^2` means `T^2` on the left of
the entire displayed expression, a term `lambda_s^2` means `T^2`
on its right, and `lambda_r lambda_s` means one `T` on each side.
These are precisely neighboring marked clocks. The derivation is
polynomial in the two transfer eigenvalues throughout.

The two complete density-force blocks therefore enter the electric
heavy residual with the same centered-average coefficient
`-(lambda_r^2+lambda_s^2)/2-5 lambda_r lambda_s/4`; the two spatial
remainders have the distinct orders and signs in (19)–(20).
Cancellation with a magnetic-current expression would have to use
these whole terms. This theorem does not assert such a cancellation.

## 7. Domains, original reader weights, and remaining sign estimate

At fixed finite volume, `M_g`, its inverse, and every coefficient
derivative in this proof are smooth bounded multiplication
operators. Smooth full-Fock gauge sections form a common dense core.
The Wilson kernel and its Haar derivatives are smooth on the compact
link group; multiplying the displayed first-order expressions by
the neighboring transfer factors gives bounded smoothing kernels.
Their thermal Hilbert–Schmidt products at the original three clocks
are consequently defined. This also follows from the complete
marked-source bounds and equation (21) of [the orientation theorem][orientation].
For `3|N`, `N>=36`, `t=N/3`, every arc remaining after the required
clock shifts has positive length. No bounded inverse transfer is
postulated. Equations on the core extend through these bounded
marked kernels and their Hilbert–Schmidt forms.

Because (16)–(17) are scalar multipliers on each native temporal
spin block, their two-arc bound also holds after weighting all four
outputs by any fixed positive matrix that is a real linear
combination of `I` and `gamma_0`. In particular it applies to the
**actual** reader weight

\[
 G_+I+(\partial_0^c c_1)\gamma_0
 \tag{21}
\]

whenever the original slopes make that matrix positive. Its two
positive block eigenvalues simply multiply the two complete squared
norms in the proof. Their values need not be estimated to justify
this conditional placement statement. More explicitly, the electric
part of the multiplier on each physical ordered pair is

\[
 \frac{(1+m)\lambda_s-\lambda_r}{\lambda_r+(1+m)\lambda_s}
       \frac{I+\gamma_0}{2}
 +\frac{\lambda_s-(1+m)\lambda_r}{\lambda_s+(1+m)\lambda_r}
       \frac{I-\gamma_0}{2}.
 \tag{22}
\]

It commutes with (21) and has modulus at most one on each projector.
The spatial multiplier has the same projectors, with the second
coefficients in (16) and (17), and modulus at most `1/(1+m)`.
Conjugating both the projectors and the weight by the actual reader
unitary in Section 6 proves the same assertion in its offdiagonal
temporal frame. No contraction in an unrelated positive spin weight
is asserted.

The [four-reader Gram theorem][readers] supplies original current
moments on the closed plane, but neither it nor (16)–(20) proves
`G_+>|partial_0^c c_1|` or the strict residual inequality in the same
reader weight. The spatial expression (15) contains a Wilson
one-particle difference which remains nonzero on flat links at
nonzero momentum. It is retained here, not replaced by a plaquette
multiplier. The complete magnetic residual must also be included in
the original full Ward residual. Accordingly the result is an
actual ordered-source identity and two-arc estimate, not B08.3.3
closure and not a score increment.

## 8. Exact replay

Run from the packet directory with Python and SymPy available
(the executed replay used SymPy 1.14.0). The following portable
retrieval recipe uses the eight immutable Git-blob endpoints
`https://api.github.com/repos/{repository}/git/blobs/{git_blob}`
specified by the manifest. It needs an installed, configured GitHub
CLI. It decodes the complete original bytes and verifies the Git blob,
SHA-256, and byte length before writing each named cache file.
An already populated cache from independently fetched immutable
files can be used instead.

```sh
python3 - <<'PY'
import base64
import hashlib
import json
import subprocess
from pathlib import Path

cache = Path('source-cache-complete-density')
cache.mkdir(exist_ok=True)
for entry in json.loads(Path('complete_density_transfer_sources.json').read_text()):
    endpoint = 'repos/{}/git/blobs/{}'.format(entry['repository'], entry['git_blob'])
    response = json.loads(subprocess.check_output(['gh', 'api', endpoint]))
    assert response['encoding'] == 'base64'
    assert response['sha'] == entry['git_blob']
    data = base64.b64decode(response['content'])
    assert len(data) == entry['bytes']
    assert hashlib.sha256(data).hexdigest() == entry['sha256']
    assert hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest() == entry['git_blob']
    (cache / entry['cache_file']).write_bytes(data)
print('PASS: eight immutable source files')
PY
python3 -I -B verify_complete_density_transfer_identity.py \
  --source-cache source-cache-complete-density \
  --output complete_density_transfer_receipt.json
```

The verifier requires the explicit cache argument and has no scratch
directory default. It uses exact Gaussian rational
arithmetic. It retains every one of the 64 states of six canonical
modes for the full Gaussian identities, checks both coherent orders
and noncommuting number/pairing coefficients, verifies the complete
native spin conversion, and checks the ordered transfer algebra and
both-arc multiplier inequalities. The separate differential-algebra
fixture has three positions and all 64 Fock states, dimension 192;
it checks composition identities and is not a Haar discretization
or a replacement physical ensemble. The receipt specifies every
executed finite fixture and binds the proof and source bytes.
Finite checks support the displayed algebra; the all-volume
statements follow from the calculations above.

Executed replay: **3,144 exact assertions**, including all twelve
Gaussian annihilation/creation rows, 192 occupied-mode block pairs
with both ordered source directions, both full spin-frame
conversions, and eight independently hash-checked source files.

[source]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/74550a0e38db543b07de0ee34fc4efd85aec0222/n1/research/cliff40_20261126/15/b08_signal/determinant/sources/source_transfer_theorem.md
[slab]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/30ef9cafee079b2ccc0cee05feab63dc65b0faeb/n1/research/continuum_20261124/all_slab_majorana_transfer.md
[clover]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7e9f165bab5eae628409d158ba6c9ec9f38cc2ce/n1/research/cliff40_20261126/15/b08_complete_current_energy_20261128/current/sources/concurrent_complete_temporal_clover_commutator.md
[connection]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7afea40e945d02113c0045ad58025cbc67d4ed1d/n1/research/november_b08_ward_sign_20261202/current_normalized_heavy_halo/connection/canonical_electric_metric_connection.md
[readers]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e29f4c008f45ef84958ac43ecf7689e26127646a/n1/research/november_b08_ward_sign_20261202/gram_changed_source_20261202/reader_closed_current_gram.md
[orientation]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e29f4c008f45ef84958ac43ecf7689e26127646a/n1/research/november_b08_ward_sign_20261202/gram_changed_source_20261202/residual_gram_ward_orientation.md
[calibration]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean
