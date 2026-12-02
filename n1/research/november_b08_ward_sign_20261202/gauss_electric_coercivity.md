# Exact Gauss coercivity for the symmetric electric derivative and the full canonical spinor

2026-12-02. Task `cliff40-16`, Issue #150, Wilson--Majorana B08.
Human operator: Li Botao. Derivation: ChatGPT GPT-6 Astra Pro,
`/root/actual_signed_face`. The coordinating `/root` independently
checked the angular-momentum constant and supplied the plaquette
uncertainty argument in Section 5. Distinct review is recorded separately.
Research input: PR #292 `2c176c5f0366f673052eabea30a6cc0397d39f59`;
current November source input: PR #268
`30ef9cafee079b2ccc0cee05feab63dc65b0faeb`.

These are exact inequalities in the original physical Gauss Hilbert
space. They preserve all six onsite canonical modes, all four output
spinor rows, all endpoint representations and both physical thermal
arcs. The canonical electric spinor below is written explicitly. It is
not identified with the original coherently marked electric clover
current. Section 6 states the exact source-position boundary.

## 1. The two distinct electric combinations

Use the original `T_a=-i sigma_a/2`, so a fundamental endpoint has
Casimir `3/4` and an adjoint endpoint has Casimir `2`. Let `L_(x,i)^a`
differentiate `U_(x,i)` by left multiplication with `exp(t T_a)`;
let `R_(x-i,i)^a` differentiate the incoming link by right multiplication
with that same element. In the notation of the complete current proof,

\[
 D_i^a(x)=L_{(x,i)}^a+R_{(x-\hat i,i)}^a.
 \tag{1}
\]

The outward Hermitian endpoint generators are

\[
 J_{{\rm out},i}^a(x)=-iL_{(x,i)}^a,\qquad
 J_{{\rm in},i}^a(x)=iR_{(x-\hat i,i)}^a.
 \tag{2}
\]

Consequently `-i D_i=J_out,i-J_in,i`, whereas the electric Gauss
generator is the **sum** of the outward generators:

\[
 G_{\rm el}^a(x)=\sum_{i=1}^3
   \bigl(J_{{\rm out},i}^a(x)+J_{{\rm in},i}^a(x)\bigr),
 \qquad (G_{\rm el}^a(x)+\rho_x^a)\Psi=0.
 \tag{3}
\]

Both endpoint triples obey the ordinary Hermitian `su(2)` commutators
and commute with each other. Different incident links commute. The
left and right endpoint actions of a shared link also commute.
No use of (3) replaces the difference in (1) by the Gauss sum.

The original six-mode matter charge and its odd spinor are exactly
those in the [native local charge construction][charge]:

\[
 \rho_x^a=-i\sum_{b,c,s}\epsilon_{abc}
                  c_{b,s}^\dagger(x)c_{c,s}(x),\qquad
 O_s(x)=\sum_a c_{a,s}(x)\rho_x^a
       =\sum_a\rho_x^a c_{a,s}(x).
 \tag{4}
\]

Here `s` runs over the two original canonical spatial spin rows. Their
full Fock dimension is `64`. The inherited exact color decomposition
has Casimir eigenvalues `0,2,6`, with dimensions `8,36,20` respectively,
and the complete CAR contact is

\[
 \sum_s\{O_s(x),O_s(x)^\dagger\}=3\rho_x^2.
 \tag{5}
\]

Neither the nonzero charge sectors nor either fermion parity is
discarded. In particular `rho_x` need not vanish on physical vectors.

## 2. Sharp control of matter charge by the actual symmetric derivative

Fix the Peter--Weyl endpoint labels `j,k` on an outgoing/incoming pair
at `x`, and couple the two outward endpoint spins to `s`. All values
`|j-k|<=s<=j+k` in integer increments are retained. Then

\[
\begin{aligned}
 \sum_a(J_{{\rm out},i}^a-J_{{\rm in},i}^a)^2
 &=2j(j+1)+2k(k+1)-s(s+1)\\
 &\ge2j(j+1)+2k(k+1)-(j+k)(j+k+1)\\
 &=(j-k)^2+j+k\ge j+k.
\end{aligned}
\tag{6}
\]

Let the onsite matter color spin be `r`, where `r=0,1,2`. The Gauss
singlet condition (3) makes the total gauge endpoint spin equal to
`r`. The triangle rule therefore gives `r<=sum_i(j_i+k_i)` on every
nonzero physical summand. The pair Casimirs commute with this total
spin and the endpoint labels. Applying (6) in their common
decomposition gives

\[
\boxed{
 \rho_x^2=r(r+1)
 \ \le\ 3r
 \ \le\ 3\sum_i(j_i+k_i)
 \ \le\ 3\sum_{i,a}(-iD_i^a(x))^2
 }
 \quad\text{on }\mathcal H_{\rm phys}.
 \tag{7}
\]

The constant `3` is optimal. Take one endpoint pair with `j=k=1`,
coupled to `s=2`, every other incident label zero, and onsite matter
spin `2`. On its Gauss singlet, the charge Casimir is `6` and the
electric difference square is `2`. Such a local summand occurs in
the full periodic lattice: put spin `1` on a closed spatial lattice
cycle, use onsite matter spin `2` and the spin-2 endpoint intertwiner
at the selected vertex, and singlet endpoint intertwiners elsewhere.
The corresponding spin-network section is nonzero. No isolated
color-charge state is inserted without its gauge flux.

Combining (5) and (7) gives the sharp full-spin contact bound

\[
\boxed{
 \sum_s\bigl(\|O_s(x)\Psi\|^2+
                 \|O_s(x)^\dagger\Psi\|^2\bigr)
 \le9\sum_{i,a}\|D_i^a(x)\Psi\|^2.
 }
 \tag{8}
\]

The two annihilation and two adjoint rows are all present. If one
instead uses the unrescaled Hermitian components
`O_s+O_s^dagger` and `i(O_s-O_s^dagger)`, their total squared form is
twice the left side of (8); no normalization of an original current
is changed here.

## 3. Exact square of all four canonical electric spinor rows

Use precisely the original Weyl matrices

\[
 \gamma_0=\begin{pmatrix}0&I_2\\I_2&0\end{pmatrix},\qquad
 \gamma_i=\begin{pmatrix}0&-i\sigma_i\\i\sigma_i&0\end{pmatrix},
 \qquad C=\gamma_2\gamma_0,
 \qquad\epsilon=\begin{pmatrix}0&1\\-1&0\end{pmatrix}.
 \tag{9}
\]

The source's canonical Majorana arrangement before the full coherent
density map is the displayed column
`(epsilon (c^dagger)^T,c)^T`. It has all four rows and both original
canonical modes per color. Keeping this column explicit, the following
identity holds on the full physical core:

\[
\boxed{\begin{aligned}
 &\sum_{\alpha=1}^4
 \left[\sum_{x,i,a}
   \left(\gamma_0\gamma_i
       \binom{\epsilon(c^a(x)^\dagger)^T}{c^a(x)}
   \right)_\alpha(-iD_i^a(x))\right]^\dagger
 \left[\sum_{y,j,b}
   \left(\gamma_0\gamma_j
       \binom{\epsilon(c^b(y)^\dagger)^T}{c^b(y)}
   \right)_\alpha(-iD_j^b(y))\right]\\
 &\hspace{25mm}=2\sum_{x,i,a}(-iD_i^a(x))^2+\sum_x\rho_x^2.
\end{aligned}}
\tag{10}
\]

Here every spatial site is summed as in the original spatially summed
sources; the explicit expression in (10) is a canonical differential
operator, not a replacement definition of `chi^E`.

For the calculation, the full four-row contraction at a fixed site
and direction is

\[
 \sum_\alpha
 \left(\gamma_0\gamma_i
       \binom{\epsilon(c^a{}^\dagger)^T}{c^a}\right)_\alpha^\dagger
 \left(\gamma_0\gamma_i
       \binom{\epsilon(c^b{}^\dagger)^T}{c^b}\right)_\alpha
 =2\delta_{ab}I+i\sum_c\epsilon_{abc}\rho_x^c.
 \tag{11}
\]

To expand the left side, the upper and lower blocks give respectively
`sum_s c_(a,s)c_(b,s)^dagger` and
`sum_s c_(a,s)^dagger c_(b,s)`. Their sum is
`2 delta_ab+sum_s(c_(a,s)^dagger c_(b,s)-c_(b,s)^dagger c_(a,s))`,
which is (11) by (4).

For two different spatial directions the Clifford factor is
`gamma_i gamma_j`; its two Pauli blocks give a color-symmetric
canonical bilinear. The two reversed direction/color terms cancel
because their electric derivatives commute. Terms at distinct sites
also cancel by the canonical anticommutators: shared-link derivatives
are left/right actions and commute, while the offsite CAR delta is
zero. This checks the complete spatial sum, not just one isolated
site.

For the remaining same-site, same-direction color terms use

\[
 [-iD_i^a,-iD_i^b]
 =i\sum_c\epsilon_{abc}(J_{{\rm out},i}^c+J_{{\rm in},i}^c).
\]

The color-antisymmetric term of (11) therefore contributes

\[
 \frac{i}{2}\sum_{a,b,c}\epsilon_{abc}\rho_x^c
                         [-iD_i^a,-iD_i^b]
 =-\sum_c\rho_x^c(J_{{\rm out},i}^c+J_{{\rm in},i}^c).
\]

Before imposing Gauss, the complete square is consequently
`2 sum(-iD)^2-sum_x rho_x dot G_el(x)`. Equation (3) turns the last
term into `+sum_x rho_x^2`, proving (10), including its sign.

Because the odd onsite marks anticommute at distinct sites, (5)
also gives the exact spatial-sum contact

\[
 \sum_s\left\{\sum_x O_s(x),\sum_y O_s(y)^\dagger\right\}
 =3\sum_x\rho_x^2.
 \tag{12}
\]

Equations (7), (10), and (12) imply that the complete charge contact
is at most `9/5` times the four-row canonical electric square in
(10). Indeed, if `sum rho^2<=3 sum(-iD)^2`, then
`3 sum rho^2 <= (9/5)(2 sum(-iD)^2+sum rho^2)`.
The constant `9/5` is optimal. For the spatial sum use the spin-1
cycle above with onsite matter spin `2` at **every** vertex of that
cycle, and spin-2 endpoint intertwiners there. Each active vertex
has electric difference square `2` and charge Casimir `6`; every
other endpoint and matter sector is a singlet. This is an admissible
nonzero global spin network. The exact finite verifier additionally
constructs one such local Gauss singlet in the complete
`9 times 64` endpoint/matter space.

## 4. Domains, physical projection and spectator states

Start on the finite Peter--Weyl polynomial functions of all original
spatial links, tensored with the complete canonical Fock space, and
apply the physical Gauss projection. This common invariant core is
dense in the physical Hilbert space. No gauge representation or Fock
state is removed in (7)--(12).

Each endpoint derivative is essentially skew adjoint on the compact
group. The nonnegative form `sum||D_i^a Psi||^2` is closed on the
intersection of its derivative domains. Finite endpoint-spin cutoffs
commute with left/right derivatives and with the Gauss projection;
they approximate every vector in this form domain in form norm.
The charges and their spinors are bounded onsite operators. Thus the
inequalities extend to that domain by closure. Equation (10), first
an identity of squared norms on the common core, supplies the closed
form of its full canonical spinor and extends by the same cutoff.
Arbitrary spectator Fock and gauge states remain tensored in every
finite calculation.

For a physical Hilbert--Schmidt column family one may apply these
forms to each column and sum. Infinite sums follow by monotone
limits of positive forms. The original current columns have finite
derivative forms at each finite cutoff: their nonempty transfer arcs
contain the smooth Wilson convolution, and all fixed-cutoff coherent
coefficients are smooth on the compact gauge space. The arguments
do not require a lower bound for a many-time Pfaffian or its inverse.

## 5. Plaquette uncertainty at the actual current cut

This section records the coordinating agent's independent supplier.
At every site choose the three cyclic positive plaquettes `(1,2)`,
`(2,3)`, `(3,1)`, based at that site. Their fundamental trace deficits
are precisely the original three spatial plaquette deficits. The
plaquette in the `(i,j)` plane contains the outgoing direction-`i`
link and not the incoming direction-`i` link at its base. With
`q_p=tr(U_p)/2`, direct differentiation and the fundamental Casimir
give

\[
 \sum_aD_i^a(x)\operatorname{tr}(T_aU_p)
 =-\frac32q_p,\qquad
 \sum_a[\operatorname{tr}(T_aU_p)]^2
 =1-q_p^2\le2(1-q_p).
 \tag{13}
\]

The trace coefficients are real for SU(2). Take any normalized
positive column family in the stated form domain and let `epsilon`
be its mean deficit over these `3N^3` plaquettes. Haar integration
by parts in the full kinematic space, followed by Cauchy--Schwarz
over the columns, plaquettes and all colors, gives

\[
\begin{aligned}
 \frac32(3N^3)(1-\epsilon)
 &\le2\left(\frac{\sum\|D_i^a(x)\,\mathrm{column}\|_2^2}
                       {\sum\|\mathrm{column}\|_2^2}\right)^{1/2}
             (2\cdot3N^3\epsilon)^{1/2},\\
 \boxed{
 \frac{\sum\|D_i^a(x)\,\mathrm{column}\|_2^2}
      {\sum\|\mathrm{column}\|_2^2}
 \ge\frac{27}{32}N^3\frac{(1-\epsilon)^2}{\epsilon}.}
\end{aligned}
\tag{14}
\]

The useful domain is `0<epsilon<1`. A normalized finite-form family
cannot have `epsilon=0`, as the integrated derivative identity would
contradict Cauchy--Schwarz. Individual differentiated columns and
individual color trace multipliers need not be physical; their full
color sums are gauge invariant and restriction to the original Gauss
space follows after those sums. No independent gauge history is
replaced by a pointwise product.

Since `sum_x rho_x^2<=6N^3 I`, equations (12)--(14) show

\[
 \boxed{
 \frac{\text{complete spatial charge-spinor contact form}}
      {\sum_{x,i,a}\|D_i^a(x)\,\mathrm{column}\|_2^2}
 \le\frac{64}{3}\frac{\epsilon}{(1-\epsilon)^2}.}
 \tag{15}
\]

The numerator includes both adjoint orders of both spin rows, applied
to this same column family. By the exact square (10), its ratio to
the full canonical electric spinor form is bounded by

\[
 \boxed{\min\left\{\frac95,
        \frac{96\epsilon}{9(1-\epsilon)^2+32\epsilon}\right\}.}
 \tag{16}
\]

For (16), write the two actual form values as the electric derivative
form and the charge Casimir form. Their ratio is at most
`(64/9) epsilon/(1-epsilon)^2` by (14) and the bounded charge. The
charge-contact/electric-spinor ratio is exactly three times that
ratio divided by two plus that ratio. This yields the second term
of (16); the first is the sharp bound of Section 3.

Now take the literal entire propagated current columns

\[
 T^{(t-2)/2}T_{\Phi_\alpha}T^{(N-t-2)/2},\qquad
 \Phi=v_1\chi^E+v_2\chi^B,
 \quad t=N/3,
\]

with any nonzero original complex coefficient pair. The
[complete source-plane theorem][plane], equation (29), gives at
this actual potential-centered cut, throughout its original domain,

\[
 \epsilon\le
 \frac{\frac{16935}{2}+6\log(m+7)+3\log1536
                    +\frac{521}{2}\log\beta}{3\beta}.
 \tag{17}
\]

Whenever its right side is below one, it may replace `epsilon` in
(15)--(16), since the two displayed functions are increasing on
`(0,1)`. At `m=-1/2`, `beta=4 log N`, the right side of (17)
is exactly

\[
 \frac{\frac{16935}{2}+6\log(13/2)+3\log1536
                    +\frac{521}{2}\log(4\log N)}{12\log N}
 \longrightarrow0.
\]

Thus the complete charge contact is small relative to the true
symmetric electric derivative form, and also to the canonical
electric spinor form, **on the entire propagated original current
plane at this cut**. This conclusion holds for every complex source
pair in that plane. It asserts no smallness on the finite prefix
where the conservative right side of (17) exceeds one.

## 6. Exact boundary for the Ward problem

The contact in (5) is the original onsite canonical matter-charge
spinor. It is not the complete point-split Ward force. The latter
retains every neighbor, all four directions, its Wilson scalar term
and every coherent contact in the current
[force calculation][force]. In particular that proof exhibits the
nonzero four-direction cubic scalar and its six Wick contractions.
Equation (3) cannot erase that remainder.

Nor is (10) the full original electric clover mark. That mark is
`beta^-1` times the original two-incident anticommutator with
`v F_m^can[lambda]`, between its original convolution and outer
factors, as in [the source-plane theorem][plane], equation (5).
Its derivative acts on the full spatial weight, full canonical
density and original coherent source; all resulting cubic and
higher Fock components remain. The complete source map is not a
coincident algebra homomorphism. This is why (10) has been written
out instead of being labeled `chi^E`.

Equations (15)--(17) place an additional operator on the already
propagated original column at the specified outer cut. A factorization
of a changed source as a local operator times the current **at the
mark itself** would put that operator inside a different thermal arc.
Its transfer to the cut used here requires an additional intertwining
or ordered comparison. No such inverse-arc transport is assumed.

These new exact Gauss, Clifford and uncertainty statements therefore
supply actual positive-form control, but not a bound for the complete
ordered Ward residual, source-frame orientation, the original negative
numerator, an admissible critical trajectory or new score credit.

## 7. Exact verification and sources

Run the adjacent `verify_gauss_electric_coercivity.py` with Python and
SymPy. It independently constructs all 64 Fock states, checks the
full CAR and original charge contact, all four Weyl rows, same-site
Clifford coefficients and offsite CAR cancellations, endpoint
half-integer couplings, and a genuine local gauge/matter spin-2
singlet in dimension `576`. That singlet saturates constants `3`,
`9` and `9/5`. It also checks the exact fundamental trace derivative
and the rational uncertainty constants. These are finite algebra
checks supporting the all-representation proof above, not a Haar
quadrature, physical Ward-sign computation or Lean certificate.

[charge]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/30ef9cafee079b2ccc0cee05feab63dc65b0faeb/n1/research/openai_november_reproduction_20261201/continuum/LOCAL_ODD_NATIVE_PARITY_REDUCTION.md
[plane]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2c176c5f0366f673052eabea30a6cc0397d39f59/n1/research/november_b08_ward_sign_20261202/negative_mass_source_plane_coercivity.md
[force]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/30ef9cafee079b2ccc0cee05feab63dc65b0faeb/n1/research/openai_november_reproduction_20261201/majorana_elimination/wilson_force_cubic_spectrum.md
