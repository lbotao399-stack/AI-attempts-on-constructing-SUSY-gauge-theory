# A quantitative lower bound for the complete physical current

28 November 2026. Author: ChatGPT, GPT-6 Astra Pro, `/root/integrated_tuning`.
Original Wilson–Majorana B08.3, Issue 149, PR 166. Input scientific head:
`a539cdbd386742764ec36ba1e963eb8bededdca7`.

**Author theorem; independent review receipts are supplied separately.**
No score or acceptance condition is changed. Every original gauge link,
canonical fermion mode, current row,
clover leaf and thermal sign is retained. Auxiliary vectors below test the
norm of the unchanged physical current; they do not replace its source.

## 1. Statement

For the original parameters

\[
N\ge36,\qquad 3\mid N,\qquad |m|\le1/2592,\qquad \beta\ge1,
\]

let \(T\) and \(T_{\chi_a}\) be the original canonically normalized
transfer and spatially summed, two-step, complete clover current. The
Hilbert–Schmidt norms in the following inequalities are on the complete
physical Hilbert space. The claim is

\[
\boxed{
 e^{-2000N^3}\beta^{-64N^3}
 \le\sum_{a=1}^4\|T_{\chi_a}\|_2^2
 \le e^{200N^3}.}
\tag{1}
\]

The same construction proves both inverse-transfer quadratic-form bounds

\[
\boxed{
\sum_a\|T^{-1/2}T_{\chi_a}\|_2^2\le e^{200N^3},\qquad
\sum_a\|T_{\chi_a}T^{-1/2}\|_2^2\le e^{200N^3}.}
\tag{2}
\]

The products in (2) mean the bounded Hilbert–Schmidt extensions supplied
by the factorizations below. No inverse transfer is applied without a
domain justification.

Write the energy as \(-\log(T/\|T\|_{\mathrm{kin}})\), where the denominator
is the norm of the same transfer on the complete kinematic Hilbert space.
Its restriction to the physical space is nonnegative. Equations (1)–(2)
imply the complete-source energy estimates

\[
\boxed{
\frac{\sum_a\operatorname{Tr}_{\mathrm{phys}}
 [T_{\chi_a}^{\dagger}(-\log(T/\|T\|_{\mathrm{kin}}))T_{\chi_a}]}
 {\sum_a\|T_{\chi_a}\|_2^2}
 \le N^3(2240+64\log\beta),}
\tag{3}
\]

and the same inequality with the energy on the other side of each mark.
These are source-bearing energy bounds, not an integrated numerator sign,
an electric-response lower bound, or a tuned mass construction.

## 2. Original density and source factors

Use exactly the canonical density and Wilson convolution already proved
in the input packet:

\[
\begin{aligned}
F_m^{\mathrm{can}}
 &=e^{-c^TA_{\mathrm{can}}c/2}
   \det B_m\,\Gamma(B_m^{-1})
   e^{-c^{\dagger}A_{\mathrm{can}}^{\dagger}(c^{\dagger})^T/2},\\
B_m&=(1+m)I+W_s,\qquad 0\le W_s\le6I,
\qquad \|A_{\mathrm{can}}\|\le3,\\
v(U)&=\exp\!\left[-\beta\sum_{p\,\mathrm{spatial}}
        \left(1-\tfrac12\operatorname{tr}_2U_p\right)\right],\\
K(U,V)&=\prod_{e\,\mathrm{spatial}}
 \exp\!\left[-\beta\left(1-\tfrac12\operatorname{tr}_2(U_e^{-1}V_e)\right)\right],\\
M_g&=(vF_m^{\mathrm{can}})^{1/2},\qquad T=M_gKM_g.
\end{aligned}
\tag{4}
\]

There are \(6N^3\) original complex canonical modes, \(3N^3\) spatial
links and \(3N^3\) spatial plaquettes. The canonical source maps are
\(F_m^{\mathrm{can}}[\psi]=cF_m^{\mathrm{can}}\) and
\(F_m^{\mathrm{can}}[\bar\psi]=F_m^{\mathrm{can}}c^{\dagger}\).
The physical four-spinor is \((u,v)^T\), with
\(\psi=v\), \(\bar\psi=u^T\varepsilon\), and
\(\varepsilon_{12}=1\). These formulas retain both coherent rows and
their distinct orderings.

The complete middle differential expression in the inherited
faithfulness theorem will be written out whenever it is used:

\[
vF_m^{\mathrm{can}}\!\left[\sum_x\chi^B_a(x)\right]
+\frac1\beta\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
       \{D_i^j,vF_m^{\mathrm{can}}[\lambda_b^j(x)]\}.
\tag{5}
\]

The corresponding full current is \(M_gK\), then (5), then \(KM_g\).
The derivative \(D_i^j\) is the original outgoing-left plus
incoming-right derivative. It is skew under Haar integration; it
commutes with \(K\). Every derivative in (5) acts on its complete
coefficient, including the fermion density.

There is no missing hopping normalization in this convention:
\(F_\kappa=(2\kappa)^{6N^3}F_m^{\mathrm{can}}\) and
\(M_{g,\kappa}=(2\kappa)^{3N^3}M_g\). The prefactor
\((2\kappa)^{-12N^3}\) in the original two-step source cancels the
three displayed powers \(3N^3+6N^3+3N^3\) exactly.

The full density satisfies

\[
\|F_m^{\mathrm{can}}\|,\quad
\|(F_m^{\mathrm{can}})^{-1}\|\le e^{40N^3},\qquad
\|\partial_eF_m^{\mathrm{can}}\|\le24e^{40N^3}.
\tag{6}
\]

Indeed each pairing exponential and its inverse has norm at most
\(e^{9N^3}\). Every eigenvalue of the complementary-minor factor lies
between \(2^{-6N^3}\) and \(8^{6N^3}\). For the derivative use the
previous exact relative bound \(12/(1+m)\le24\). For \(D_i^j\), the
last constant becomes 48. Also \(\|T\|_{\mathrm{kin}}\le e^{40N^3}\).

## 3. A complete physical test with a positive overlap

The fully occupied state means the product of creation operators for
**all** \(6N^3\) original modes, with the fixed canonical ordering.
It is a unit vector and is invariant under the site gauge group:
the adjoint color rotations have determinant one.

Its full-density matrix element is exactly one. More precisely,
annihilation on its bra gives zero, and creation on its ket gives zero.
The complementary-minor factor on this state is one. Consequently the
matrix element of \(F_m^{\mathrm{can}}\) between this state and itself
is one, while the full source matrix element between its bra and a
state with one hole is the original creation coefficient. Its
annihilation coefficient into this bra is zero. The statement follows
from the full finite density (4), including every pairing factor; it is
not an occupation-sector replacement of that density.

Use the physical test vector

\[
M_g^{-1}v^{1/2}|\mathrm{full}\rangle
=(F_m^{\mathrm{can}})^{-1/2}|\mathrm{full}\rangle.
\tag{7}
\]

For each original output \(a\), apply the adjoint of the **entire**
expression (5) to \((Kv^{1/2})|\mathrm{full}\rangle\), and then apply
\(M_g^{-1}\). These are the second set of test vectors. All their
fermion occupation degrees are retained. Their squared norms sum to at
most

\[
2^{24}N^6e^{120N^3},
\tag{8}
\]

while (7) has squared norm at most \(e^{40N^3}\). To check (8), note

\[
|D_i^jv|\le4\beta v,\qquad
|D_i^j(Kv^{1/2})|\le2\beta Kv^{1/2},\qquad
0<Kv^{1/2}\le1.
\tag{9}
\]

A full row of the magnetic part has coefficient norm at most
\(36N^3e^{40N^3}\). A full row of the adjoint electric part acting on
\(Kv^{1/2}\) is bounded by
\(1008N^3 e^{40N^3}vKv^{1/2}\): its terms are respectively
\(4\beta+48+4\beta\), there are \(9N^3\) direction-color-site
occurrences, and each complete Clifford row has absolute coefficient
sum at most two. All four rows therefore have combined norm at most
\(2^{12}N^3 e^{40N^3}vKv^{1/2}\). Multiplication by
\(M_g^{-1}\) proves (8).

For the comparison in the middle, use the auxiliary physical vectors
obtained by applying the adjoint of the complete linear magnetic CAR
polynomial to \(|\mathrm{full}\rangle\), and multiplying by
\(Kv^{1/2}\). The CAR polynomial contains the original four-spinor
\((\varepsilon(c^{\dagger})^T,c)^T\), all three colors and every
magnetic clover. The action on the fully occupied state itself removes
its vanishing terms; no projection is performed on a source or on the
physical space.

The sum of their inner products with the adjoint-(5) vectors is exactly

\[
\boxed{
\int dU\,v(U)(Kv^{1/2})(U)^2
\;2\sum_{x,j,\,1\le i<k\le3}(F_{ik}^j(x;U))^2.}
\tag{10}
\]

Here is the electric cancellation, including its full-spinor origin.
In the pinned frame,
\(\gamma_0=\left(\begin{smallmatrix}0&I\\I&0\end{smallmatrix}\right)\)
and
\(\gamma_i=\left(\begin{smallmatrix}0&i\sigma_i\\-i\sigma_i&0\end{smallmatrix}\right)\).
The coherent creation map is \((\varepsilon,0)^T\). Summing **all four**
output positions and both coherent input positions gives the magnetic
norm \(2\sum(F_{ik}^j)^2\) and electric–magnetic cross coefficients
\(-2\epsilon_{ik\ell}\). The formal adjoint of the electric
anticommutator has the additional minus sign from
\((D_i^j)^\dagger=-D_i^j\). Thus the cross integral is exactly

\[
\frac2\beta\sum_{x,j,i<k,\ell}\epsilon_{ik\ell}
\int dU\,F_{ik}^j(x;U)
 D_\ell^j\!\left[v(U)(Kv^{1/2})(U)^2\right]=0.
\tag{11}
\]

After Haar integration by parts, each derivative of \(F_{ik}^j\) is
zero: the surviving \(\ell\) is distinct from \(i,k\), and the
original \((i,k)\) clover has no direction-\(\ell\) link. No lattice
Bianchi identity or field equation is asserted. This is the literal
link support of the complete four-leaf clover. All higher-hole terms of
the adjoint-(5) vector remain present and are orthogonal to the explicitly
constructed one-hole test vector. This is an inner-product calculation,
not a projected definition of the current.

## 4. Quantitative lower bound for (10)

Use the geodesic angle on each original SU(2) link. In the outer integral,
put every link in the ball of radius \(1/(1024\sqrt\beta)\) centered at
the identity, except the direction-1 link based at \(x+\widehat2\),
whose center is
\(\exp[i\sigma_3/(16\sqrt\beta)]\). This specifies a subset of the
original integration domain only for a lower bound on the positive
integral (10).

At these centers the original \((1,2)\) clover based at \(x\) has

\[
F_{12}^3(x)=\tfrac12\sin(1/(16\sqrt\beta)).
\]

Its four-leaf product Lipschitz bound is at most eight times the common
link radius in each color coefficient. Since \(\sin u\ge u/2\) for
\(0\le u\le1\), throughout these balls

\[
|F_{12}^3(x)|\ge\frac1{128\sqrt\beta},\qquad
2\sum(F_{ik}^j)^2\ge\frac1{8192\beta}.
\tag{12}
\]

For the inner integral defining \(Kv^{1/2}\), put all original spatial
links in the identity-centered ball of the same radius. All spatial
plaquette angles in either field are at most \(1/(2\sqrt\beta)\);
the relative link angles are at most \(1/(8\sqrt\beta)\). Therefore
the original weights obey

\[
v(U)\ge e^{-3N^3/8},\qquad
v(V)^{1/2}\ge e^{-3N^3/16},\qquad
K(U,V)\ge e^{-3N^3/128}.
\tag{13}
\]

Normalized Haar measure of an SU(2) ball of radius \(r\le1\) is
\((2/\pi)\int_0^r\sin^2s\,ds\), which is at least \(r^3/24\).
For the stated radius this is at least
\(2^{-36}\beta^{-3/2}\). Both inner integrals and the outer integral
retain all \(3N^3\) links. Equations (12)–(13) therefore give the exact
lower bound

\[
\begin{aligned}
\text{(10)}
&\ge (8192\beta)^{-1}e^{-3N^3}
       (2^{-36}\beta^{-3/2})^{9N^3}\\
&\ge e^{-340N^3}\beta^{-15N^3}.
\end{aligned}
\tag{14}
\]

There is no assertion that a fixed-field current approximates a
gauge-integrated current. Only the nonnegative auxiliary integral (10)
has been bounded on this subset.

## 5. No inverse-smoothing loss

The inherited complete Wilson half-conjugation estimate and its
full-representation kinetic moment bound imply, on one link and for
\(\beta\ge1\),

\[
\|K^{-1/2}U^{\pm1}K\|
\le\sqrt{\lambda_0}
\left[1+\frac{2+\max\{2\sqrt{\beta/e},8/e\}}\beta\right]
\le16\sqrt{\lambda_0}.
\tag{15}
\]

The link eigenvalue \(\lambda_0\) is the exact Wilson eigenvalue
\(2e^{-\beta}I_1(\beta)/\beta\), and \(0<\lambda_0\le1\).
Every original spatial clover leaf has four distinct links. Applying
(15) on those links and \(\|K^{1/2}\|=\sqrt{\lambda_0}\) on every
other link proves that the combined squared norm after \(K^{-1/2}\)
of the complete magnetic test vectors in section 3 is at most

\[
2^{42}N^6\lambda_0^{3N^3}\le2^{42}N^6.
\tag{16}
\]

For example, each color coefficient of a clover is bounded by
\(2\cdot16^4\lambda_0^{3N^3/2}\), there are \(9N^3\) such
coefficients, and each complete magnetic spinor coefficient has
Euclidean norm \(\sqrt2\). These give
\(18\sqrt2\,16^4N^3<2^{21}N^3\) before squaring.
Equation (16) proves that these particular complete physical test
vectors belong to the quadratic-form domain of \(K^{-1}\); no
arbitrary smooth vector is passed through an inverse convolution.

Twice applying Cauchy–Schwarz now gives, with no deletion of any current
matrix element,

\[
\begin{aligned}
\sum_a\|T_{\chi_a}\|_2^2
&\ge
\frac{\bigl[\text{(10)}\bigr]^4}
 {(2^{42}N^6)^2\,e^{40N^3}\,(2^{24}N^6e^{120N^3})}\\
&\ge
2^{-108}N^{-18}e^{-1520N^3}\beta^{-60N^3}\\
&\ge e^{-2000N^3}\beta^{-64N^3}.
\end{aligned}
\tag{17}
\]

The first Cauchy–Schwarz inequality pairs the magnetic tests with the
full adjoint-(5) vectors through \(K^{\mp1/2}\). The second pairs the
actual current with the two sets of physical test vectors (7)–(8).
For the last inequality use \(\log N\le N^3\), \(\log2\le1\),
\(N^3\ge1\), and \(\beta\ge1\).

## 6. Upper bounds and source energy

The original two-step source kernel has operator norm at most
\(72N^3e^{80N^3}\) at every pair of gauge configurations. This follows
directly from its full clover coefficient bound, (6), \(v,K\le1\),
and the two outer \(M_g\) factors. The entire Fock space has dimension
\(2^{6N^3}\); both boundary Haar spaces have measure one. Summing all
four output rows gives

\[
\sum_a\|T_{\chi_a}\|_2^2
\le4\cdot72^2N^6 e^{160N^3}2^{6N^3}
\le e^{200N^3}.
\tag{18}
\]

For the left inverse form, the exact factorization is

\[
\|T^{-1/2}T_{\chi_a}\|_2^2
=\|K^{1/2}\,\text{(5)}_a\,K M_g\|_2^2.
\tag{19}
\]

The equality is an identity of the closed quadratic forms of the
injective positive transfer. For precision, the polar decomposition of
\(K^{1/2}M_g\) has a unitary polar factor: both this operator and its
adjoint are injective with dense range, also on the physical space.
Consequently \(T^{-1/2}M_gK^{1/2}\) extends to that unitary's adjoint.
Factor the unchanged current as
\((M_gK^{1/2})(K^{1/2}\,\text{(5)}_a\,KM_g)\).
The latter factor is Hilbert–Schmidt by (20), which proves both the
form-domain statement and (19). A derivative of the
original Wilson kernel satisfies \(|D_i^jK(U,V)|\le\beta K(U,V)\).
Thus the kernel of \(\text{(5)}_a K\) is bounded by
\(2^{10}N^3e^{40N^3}\): the complete electric terms cost
\(4\beta+48+2\beta\), and the full magnetic term costs 36.
Since \(\|K^{1/2}\|\le1\), the same calculation as (18) gives

\[
\sum_a\|K^{1/2}\,\text{(5)}_a\,K M_g\|_2^2
\le2^{22}N^6e^{120N^3}2^{6N^3}
\le e^{200N^3}.
\tag{20}
\]

The other side follows from the original coherent adjoint
\(T_{\chi_a}^{\dagger}=(-C\gamma_0)_{ab}T_{\chi_b}\);
the complete four-spinor matrix is unitary. This proves (2) without
changing temporal boundary conditions.

Finally scalar Jensen applied to the complete positive spectral weights
\(|\langle r,T_{\chi_a}s\rangle|^2\), retaining every physical state
and every output, gives

\[
\frac{\sum_a\operatorname{Tr}
 [T_{\chi_a}^{\dagger}(-\log(T/\|T\|_{\mathrm{kin}}))T_{\chi_a}]}
 {\sum_a\|T_{\chi_a}\|_2^2}
\le
\log\!\left(
\frac{\|T\|_{\mathrm{kin}}
       \sum_a\|T^{-1/2}T_{\chi_a}\|_2^2}
      {\sum_a\|T_{\chi_a}\|_2^2}\right).
\tag{21}
\]

Equations (1), (2) and (6) yield (3). The inverse moment bounds justify
the logarithmic moment before Jensen is invoked.

## 7. Exact scope

This is a new quantitative full-physical-source supplier. Its bound
permits exponentially small long-time current signals and does not
divide an absolute error estimate by an unknown signal. It does not
compare the mixed electric current with the complete current, estimate
all terms of the original Ward defect relative to that current, prove
the required integrated endpoint signs, or select admissible tuned
masses. Those are separate acceptance leaves.

Independent analytic review must check the coherent filled-state
coefficient, the exact support cancellation (11), canonical factors,
quadratic-form domains, all constants, and unchanged physical scope.

## 8. Reproduction and pinned source basis

Run `python3 -B verify_complete_current_short_time_bound.py --check` in
this directory. Python 3.12.14 and SymPy 1.14.0 executed all **5 declared
grouped exact checks, comprising 389 exact assertions**. The 64-state
canonical density is an auxiliary complete algebra fixture with six
complex modes and nonzero pairing terms. The calculation retains all
64 states, all four spinor output positions, every color and every
electric and magnetic direction. Its two naturally vanishing test-vector
rows are produced by the action on the fully occupied state; the code
does not remove source rows. The remaining groups verify all clover
paths, the exact support cancellation, all rational constants, and the
immutable source bytes. These checks supplement the arbitrary-volume
proof; they are not an evaluation of the physical \(N=36\) integral.

The complete inputs were fetched at the immutable GitHub commit named
above. `source_registry.json` records repository paths, SHA-256 hashes,
Git blob SHA-1 hashes and exact byte counts. The checker verifies its
fixed registry hash and every copied source hash. Its inputs are local
to this packet and remain reproducible after relocation.

1. `sources/full_physical_chi_faithfulness.md`, sections 1–4: the full
   coherent map and complete source differential expression.
2. `sources/current_and_ward.md`, equations (1)–(5): the original Wilson
   weight, canonical normalization, all four clover paths and current.
3. `sources/source_transfer_theorem.md`, equations (3), (8), (19): the
   full density, exact odd source order and original Wilson convolution.
4. `sources/thermal_response.md`, equation (2): canonical density and
   the \(6N^3\)-mode complementary-minor factor.
5. `sources/weighted_wilson_source_transport.md`, sections 1, 5, 8:
   full-representation half-conjugation, kinetic smoothing and complete
   density derivative bounds.
6. `sources/verify_strict_physical_wronskian.py`, `original_frame`: the
   immutable original Clifford convention checked in the full spinor
   calculation.
