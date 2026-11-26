# Complete physical saturation on the signed canonical mass interval

26 November 2026, America/Los_Angeles. Human operator: Li Botao
(`lbotao399-stack`). AI authors: ChatGPT, GPT-6 Astra Pro,
`/root/b08_direct_ward` (saturation, normalization, marked responses and
exact verifier) and coordinating `/root` (complete block contraction,
its charge orientation and the strengthened fixed-degree bound).
Separate AI review is recorded outside this note. No human referee,
formal proof assistant certification, B08 completion or score change is claimed.

**Input:** main `a4d470c9c68d30df6db51bd42ad8749dffe54de9`;
PR173 science `94e92ae5657274ee132779de563dae700ac32a1a`.
The original PR75 Ward definition and original canonical normalization
are unchanged. The exact paths and blob identities are in
`source_registry.json`.

The new estimate integrates **every retained Majorana generator**, including
the complete original-original source contact, without an inverse of the
physical Wilson operator. Its price per pair of original source rows is
2592, with no retained-volume Gaussian factor. A strict refinement proves
that every fixed-degree coefficient is exponentially small relative to the
positive lifted normalizer. This supplies upper bounds and exposes why
those upper bounds alone cannot prove the original Ward determinant margin.

## 1. The original compact law and its two scalar normalizers

Use the full canonical Wilson--Majorana operator and the increasing-coordinate
forest average of the fine-gap source, equations (1), (3)--(10). There are
`12 V_0` fine and `12 V_c` retained Grassmann generators; in this original
side-three block `V_0=81 V_c`. Every spin and color mode is retained.
The real compact gauge field is unrestricted, and

\[
 |m|\le\frac1{2592},\qquad M=2592,\qquad
 L=D_W+Q^\dagger Q,\qquad G=L^{-1},
 \qquad QQ^\dagger=I,\qquad QC_f^{-1}Q^T=C_c^{-1}.
 \tag{1}
\]

Here `C_f,C_c` are the existing unitary charge matrices on the complete
fine and retained spaces. The oriented measures are the original
`d_C\lambda=d\lambda/\operatorname{Pf}C_f` and
`d_C\chi=d\chi/\operatorname{Pf}C_c`; their orientation is fixed by the
original Gaussian identities. The positive lifted fine multiplier is

\[
 \mathcal W_f=\frac{\operatorname{Pf}(C_f L)}
                    {\operatorname{Pf}C_f}>0.
 \tag{2}
\]

For any nonnegative original gauge weight `w`, including all the original
normalized coarse kernels when conditioning on a coarse field, write

\[
 H_{\rm lift}=\int w\,\mathcal W_f\,dH,\qquad
 d\mu_{\rm lift}=H_{\rm lift}^{-1}w\,\mathcal W_f\,dH,\qquad
 H_{\rm body}=3^{-6V_c}H_{\rm lift}.
 \tag{3}
\]

Independent forest Haar variables are included in `dH` when present.
The last identity is the exact body of the original blocked density at
zero retained field and zero original source. It is **not** the fully
saturated physical partition function.

For an arbitrary finite family of original linear source rows, let `F`
be their complete map, with every original endpoint Haar rotation.
The exact blocked density relative to `d_C\chi` is

\[
 3^{-6V_c}\mathcal W_f
 \exp\left\{
 -\frac12\chi^TC_cD_{\rm out}\chi
 +\sqrt3\,\eta^TFGQ^\dagger\chi
 -\frac12\eta^TFGC_f^{-1}F^T\eta
 \right\},\qquad
 D_{\rm out}=3(I-QGQ^\dagger).
 \tag{4}
\]

This is the full-source identity in the pinned source module and
complete compact quartic note. In particular the final term in (4)
is present throughout the proof.

## 2. Strong cell coercivity and the complete Gaussian contraction

The actual forest cell inequality, with the existing Wilson positive part
`W=(1/2)\sum_\mu(T_\mu-I)^\dagger(T_\mu-I)`, says

\[
 \|\psi\|^2\le1296\langle\psi,W\psi\rangle+\|Q\psi\|^2.
 \tag{5}
\]

Since \(\operatorname{Re}L=mI+W+Q^\dagger Q\), (5) gives the stronger estimate

\[
 \boxed{\displaystyle
 \operatorname{Re}\langle\psi,L\psi\rangle
 \ge\frac1M\|\psi\|^2+\frac{1295}{1296}\|Q\psi\|^2.}
 \tag{6}
\]

This uses \(m+1/1296\ge1/2592\), so the entire signed interval is included.

Consider the following **full** fine-plus-retained matrix:

\[
 \boxed{\displaystyle
 \begin{pmatrix}
 -G/M&GQ^\dagger/\sqrt M\\
 QG/\sqrt M&I-QGQ^\dagger
 \end{pmatrix}
 \text{ has operator norm at most }1.}
 \tag{7}
\]

For arbitrary test vectors \((a,b)\), put
\(\psi=G(a/\sqrt M-Q^\dagger b)\). Its image under the displayed matrix is
\((-\psi/\sqrt M,b+Q\psi)\), and the exact norm difference is

\[
 \begin{aligned}
 &\|\psi/\sqrt M\|^2+\|b+Q\psi\|^2-\|a\|^2-\|b\|^2\\
 &=-\|a-\psi/\sqrt M\|^2
   +\frac2M\|\psi\|^2+\|Q\psi\|^2
   -2\operatorname{Re}\langle\psi,L\psi\rangle\\
 &\le-\|a-\psi/\sqrt M\|^2
      -\frac{647}{648}\|Q\psi\|^2\le0.
 \end{aligned}
 \tag{8}
\]

This proves (7) without a sector restriction or a physical inverse.
In particular,

\[
 \|I-QGQ^\dagger\|\le1,\qquad \boxed{\|D_{\rm out}\|\le3}.
 \tag{9}
\]

For reference, (6) also gives the optional cross-row improvement

\[
 \|GQ^\dagger\|^2,\ \|QG\|^2
 \le\frac{M}{4(1295/1296)}
 =\frac{839808}{1295}.
 \tag{10}
\]

Indeed, with \(\psi=GQ^\dagger b\), the right side of
\(\operatorname{Re}\langle\psi,L\psi\rangle
=\operatorname{Re}\langle Q\psi,b\rangle\) is at most
\(\|Q\psi\|\|b\|\); maximizing this scalar quadratic proves (10).
The adjoint has the same Hermitian part.

## 3. Exact retained saturation, charge orientation and source coefficients

In the proof only, change retained integration variables to
\(\zeta=\sqrt3\,\chi\). The original oriented measure transforms as

\[
 d_C\chi=3^{6V_c}d_C\zeta.
 \tag{11}
\]

Thus the factor \(3^{-6V_c}\) in (4) cancels exactly. No scalar is set to
one before this full integration.

Let \(u=C_f^{-1}F^T\eta\), so
\(\eta^TF=-u^TC_f\). The exponent in (4), after (11), is exactly

\[
 -\frac12
 \begin{pmatrix}u\\\zeta\end{pmatrix}^{T}
 \begin{pmatrix}C_f&0\\0&C_c\end{pmatrix}
 \begin{pmatrix}-G&GQ^\dagger\\QG&I-QGQ^\dagger\end{pmatrix}
 \begin{pmatrix}u\\\zeta\end{pmatrix}.
 \tag{12}
\]

The original real forest average is trivial on spin and obeys the
intertwining identity \(C_fQ^\dagger=Q^TC_c\). Together with
\(C_fG=G^TC_f\), this makes the entire matrix in (12) skew.
On replacing \(u\) by \(a/\sqrt M\),
the last two matrices become the unitary charge matrix times the
contraction (7). Its norm is at most one.

For any ordered \(2k\) original source labels, the coefficient after
saturating **all \(12V_c\) retained generators** is consequently bounded by

\[
 \boxed{\displaystyle
 \left|[\eta_{\alpha_1}\cdots\eta_{\alpha_{2k}}]
 \int d_C\lambda\,
 e^{-\lambda^TC_fD_W\lambda/2+\eta^TF\lambda}\right|
 \le
 \mathcal W_f\,M^k
 \prod_{j=1}^{2k}\|F_{\alpha_j,\cdot}\|_2.}
 \tag{13}
\]

To see the coefficient bound without a Wick pairing overestimate,
orthonormalize the \(2k\) columns \(C_f^{-1}F_{\alpha_j,\cdot}^{T}\)
inside their full fine space. Their exterior volume is at most the
product of their norms. Congruence by their isometry and the identity
on the complete retained space preserves the operator-norm upper bound.
The coefficient is the Pfaffian of this full skew matrix. Its absolute
value is at most one because its determinant has absolute value at
most one. Restoring the exterior volume and the factor
\((\sqrt M)^{2k}\) proves (13). If the source columns are dependent,
their exterior volume and this coefficient both vanish. This is a
coefficient estimate on the full matrix, not a change of the theory.

The bound is valid when \(D_W\) or \(D_{\rm out}\) is singular. Their
inverses were never used. It includes all source-source contacts in
(4), even when those contacts supply the entire nonzero coefficient.

More generally, for any complete polynomial in the original fine
fermions and external marks, sum (13) coefficient by coefficient.
At fine radius \(\sqrt M\) and the specified external radii, full
physical Berezin integration has operator norm at most \(\mathcal W_f\).
Every coefficient of an arbitrary complete interaction polynomial
is included in this statement.

Integrating (13) against the actual nonnegative gauge weight gives

\[
 \boxed{\displaystyle
 \frac{|\widehat O|}{H_{\rm lift}}
 \le M^k\,\mathbb E_{\rm lift}
       \prod_{j=1}^{2k}\|F_{\alpha_j,\cdot}\|_2,}
 \tag{14}
\]

where \(\widehat O\) denotes the raw, fully saturated original coefficient.
For every measurable original fine-gauge event \(E\), the same proof gives

\[
 \frac{|\widehat O_E|}{H_{\rm lift}}
 \le M^k\,\mathbb E_{\rm lift}
       \left[1_E\prod_{j=1}^{2k}\|F_{\alpha_j,\cdot}\|_2\right].
 \tag{15}
\]

Thus an actual compact-complement probability or moment transfers with
no exponential retained-Gaussian price. Relative to \(H_{\rm body}\),
the right sides of (14)--(15) acquire \(3^{6V_c}\).

For the complete terminating linear-source polynomial, the canonical
absolute coefficient norm satisfies

\[
 \frac{\|\widehat{\mathcal Z}(\eta)\|_\rho}{H_{\rm lift}}
 \le
 \mathbb E_{\rm lift}
 \cosh\!\left(\sqrt M\sum_\alpha
                 \rho_\alpha\|F_{\alpha,\cdot}\|_2\right).
 \tag{16}
\]

This follows by summing all even source subsets; their elementary
symmetric sum is bounded by the corresponding power divided by its
factorial. No truncation in source degree is taken.

## 4. Strict contraction and the size of every fixed-degree signal

The original hopping operator gives \(\|D_W\|\le8+1/2592\), hence

\[
 \|L\|\le9+\frac1{2592}=\frac{23329}{2592}.
 \tag{17}
\]

For \(\psi=GQ^\dagger b\), equations (6) and \(QQ^\dagger=I\) yield

\[
 \begin{aligned}
 \|(I-QGQ^\dagger)b\|^2
 &=\|b\|^2-2\operatorname{Re}\langle\psi,L\psi\rangle
                     +\|Q\psi\|^2\\
 &\le\|b\|^2-\frac2M\|\psi\|^2\\
 &\le\left(1-\frac{2\cdot2592}{23329^2}\right)\|b\|^2.
 \end{aligned}
 \tag{18}
\]

The last step uses
\(\|b\|=\|Q^\dagger b\|=\|L\psi\|\le\|L\|\|\psi\|\).
With the following explicit rational constant,

\[
 q=1-\frac{2592}{23329^2}
   =\frac{544239649}{544242241}<1,
 \qquad \boxed{\|I-QGQ^\dagger\|\le q},
 \tag{19}
\]

the bound follows from
\(1-2x\le(1-x)^2\) and \(1-x>0\).
The letter \(q\) in (19) is only this scalar norm bound, not the
source quadratic \(q_2\) of the input notes.

There is an exact strengthening of (13):

\[
 \boxed{\displaystyle
 |\widehat O(U)|
 \le \mathcal W_f(U)M^k
 q^{\max(6V_c-k,0)}
 \prod_{j=1}^{2k}\|F_{\alpha_j,\cdot}(U)\|_2.}
 \tag{20}
\]

After the source orthonormalization used in (13), the full skew matrix
has size \(12V_c+2k\), norm at most one, and retained block norm at
most \(q\). Its difference from the matrix with only that same full
retained block is a border matrix of rank at most \(4k\).
The singular-value rank inequality therefore puts at least
\(12V_c-2k\) singular values below \(q\), when this number is positive.
All other singular values are at most one. Taking the square root
of the determinant proves (20). The rank comparison is solely an
estimate on the full matrix; every retained and original source
generator is still present.

The exponent is optimal from just these two norm bounds:
pair each of \(2k\) source coordinates with a different retained
coordinate at strength one, and pair the remaining retained
coordinates at strength \(q\). The full skew matrix has norm one
and Pfaffian absolute value \(q^{6V_c-k}\), for \(k\le6V_c\).
The verifier checks this exact extremal matrix.

For \(k=0\), the original block identity is

\[
 \frac{\operatorname{Pf}(C_fD_W)}{\operatorname{Pf}C_f}
 =\mathcal W_f\,
   \frac{\operatorname{Pf}[C_c(I-QGQ^\dagger)]}
        {\operatorname{Pf}C_c},
 \tag{21}
\]
so
\[
 \left|
 \frac{\operatorname{Pf}(C_fD_W)}
      {\operatorname{Pf}C_f\,\mathcal W_f}
 \right|\le q^{6V_c}.
 \tag{22}
\]

For the full thermal physical partition function, integrate every coarse
gauge field as well, using the exact normalization of the original
kernels. The original positive-transfer result then gives

\[
 \boxed{\displaystyle
 0<\frac{Z_{\rm physical}}{H_{\rm lift}}\le q^{6V_c}.}
 \tag{23}
\]

Here \(H_{\rm lift}\) is integrated over the same full coarse gauge
domain. Relative to the actual unsaturated body the corresponding
upper bound is \((3q)^{6V_c}\). Conditional fixed-coarse saturated
functionals need not be positive.

Equations (20) and (23) prove that lifted-normalized fixed-degree
physical signals themselves can carry an exponential volume cost.
They do not diagnose an average-sign problem for the original
absolute Pfaffian measure. In particular an absolute upper error
bound at the scale \(H_{\rm lift}\) does not establish a relative
error bound for a Ward determinant.

## 5. All canonical mass marks and the original bare-coupling response

In this section \(\widehat O\) has \(2k\) original canonical source
rows, held fixed during mass differentiation. This includes the
original PR75 current rows; the hopping-variable conversion is not
being differentiated. The original mass insertion is

\[
 \Sigma=\frac12\lambda^TC_f\lambda,\qquad
 \partial_m^r\widehat O=\widehat{\,O(-\Sigma)^r\,}.
 \tag{24}
\]

The unitary skew charge form is the sum of \(6V_0\) orthonormal
exterior pairs. Its \(r\)-th power has at most
\(r!\binom{6V_0}{r}\) such complete ordered products, all of unit row
norm. Applying (20) to every product gives

\[
 \boxed{\displaystyle
 \frac{|\partial_m^r\widehat O|}{H_{\rm lift}}
 \le r!\binom{6V_0}{r}M^{k+r}
 q^{\max(6V_c-k-r,0)}
 \mathbb E_{\rm lift}\prod_{j=1}^{2k}\|F_{\alpha_j,\cdot}\|_2.}
 \tag{25}
\]

This is a bound on a raw derivative divided by the scalar at its
evaluation point, not a derivative of the quotient by that scalar.
For fixed rows the left side vanishes identically when
\(r>6V_0-k\). If source maps themselves depend on the differentiated
parameter, the full Leibniz sum of differentiated rows is required.
The same rule includes every derivative of a source contact.

For the **full original physical gauge integral**, after integrating
all normalized coarse kernels, use the original parameter
\(\beta=4/g^2\). The Wilson action is
\(S_W=2\sum_p(2-\operatorname{tr}_{\mathbf2}U_p)\), and

\[
 0\le S_W/4\le12V_0.
 \tag{26}
\]

The original PR75 bare current rows are independent of \(\beta\).
The exact centered derivative is

\[
 (\partial_\beta+6V_0)^p\partial_m^r\widehat O
 =
 \widehat{\,O(-\Sigma)^r(6V_0-S_W/4)^p\,}.
 \tag{27}
\]

Consequently,

\[
 \boxed{\displaystyle
 \frac{|(\partial_\beta+6V_0)^p
                    \partial_m^r\widehat O|}{H_{\rm lift}}
 \le(6V_0)^p r!\binom{6V_0}{r}M^{k+r}
 q^{\max(6V_c-k-r,0)}
 \mathbb E_{\rm lift}\prod_{j=1}^{2k}\|F_{\alpha_j,\cdot}\|_2.}
 \tag{28}
\]

These formulas include every mixed mass/coupling mark. The centering
in (27) is exactly multiplication of all raw amplitudes by the same
scalar \(e^{6\beta V_0}\). It changes no Ward quotient.
For a prescribed coarse field, differentiating the conditional kernel
also produces its full score, so (27) must not be applied to that
conditional law without those extra terms.

At fixed output coupling, the actual tangent direction remains

\[
 \partial_m-
 \frac{\partial_m\beta_0}{\partial_\beta\beta_0}\partial_\beta.
 \tag{29}
\]

The common scalar part \(6V_0\) in (27) cancels from the derivative of
any ratio of the equally homogeneous current determinants. Thus the
raw derivative entries in that determinant Wronskian can use the
\(r=1,p=0\) and \(r=0,p=1\) prices in (28), multiplied by the actual
ratio in (29). No bound or nonvanishing of \(\partial_\beta\beta_0\)
is supplied by this calculation.

## 6. Complete terminal saturation of the actual PR173 analytic domain

This consequence uses the actual PR173 first-step theorem, not merely
the pointwise bound. It is conditional on one admissible fixed real
coarse center and uses that theorem's original mass, coarse and
source radii.

Its body-normalized density is exactly

\[
 \frac{\rho_{\rm out}(\bar U,\chi,\eta;m+\delta)}
      {\rho_{\rm out}(\bar U,0,0;m+\delta)}
 =
 \exp\{q_{\chi\chi}(U(v),m)
       +\log\Xi(\chi,\eta,\delta,a)-\log\Xi(0,0,\delta,a)\}.
 \tag{30}
\]

The external quadratic is frozen at the **real stationary field and
real center mass**. Every mass and coarse displacement of that
quadratic is already in the nonempty logarithm. Its matrix is an
actual \(D_{\rm out}\), so (9) applies.

For every complete retained/source polynomial \(P\), the following
terminal functional is contractive at the existing retained radius
two:

\[
 \boxed{\displaystyle
 \left\|3^{-6V_c}\int d_C\chi\,
 e^{-\chi^TC_cD_{\rm out}(U(v),m)\chi/2}P(\chi,\eta)\right\|_\rho
 \le\|P\|_{2,\rho}.}
 \tag{31}
\]

For a canonically ordered retained monomial of degree \(2j\), its
complementary Pfaffian has absolute value at most \(3^{6V_c-j}\),
by (9). The displayed scalar leaves \(3^{-j}\le2^{2j}\).
Odd retained degrees integrate to zero. Summing absolute coefficients,
with all external marks unchanged, proves (31). No inverse of this
reference quadratic is required.

The rooted sets in the one-copy and PR173 theorem are **whole coarse
cells**, so summing their bound (17) over all cells gives

\[
 \|\log\Xi(\chi,\eta,\delta,a)-\log\Xi(0,0,\delta,a)
     \|_{2,\rho,r_m,\sigma_{\rm coarse}}\le bV_c/2.
 \tag{32}
\]

The subtraction in (32) removes precisely the retained/source-empty
coefficients of the same exact series. It does not double the norm.
Exponentiating in the complete coefficient algebra and applying
(31) proves

\[
 \boxed{\displaystyle
 \left\|
 \frac{\mathcal Z_{\rm sat}(\bar U,\eta;m+\delta,a)}
      {H_{\rm lift}(\bar U;m+\delta,a)}
 \right\|_{\rho,r_m,\sigma_{\rm coarse}}
 \le \exp(bV_c/2).}
 \tag{33}
\]

The nonzero analytic denominator here is the PR173 lifted normalizer,
with its full complex mass/coarse response. The exact scalar relation
is \(H_{\rm body}=3^{-6V_c}H_{\rm lift}\), also on that analytic
domain. Thus (31) is the precise factor needed to pass (30) to (33).

For example the complete external-source norm of the derivative of
the ratio in (33), at its center, is bounded by

\[
 n!\,\alpha!\,
 r_m^{-n}\sigma_{\rm coarse}^{-|\alpha|}
 \exp(bV_c/2).
 \tag{34}
\]

This includes every retained/source coefficient before full saturation,
and every mass/coarse Taylor degree. A coarse-background derivative
in (34) is not the bare-coupling derivative in (29).

A useful error-transfer form is immediate: for any two complete
polynomials including their exact normalization factors over the
same \(H_{\rm lift}\), with the same frozen reference Gaussian, a norm error
\(r\) at retained radius two gives a fully saturated,
\(H_{\rm lift}\)-scaled error at most \(r\). There is no denominator
\(1-r\) and no need to divide the two physical partition functions
separately. The actual matching error between the reference and the
original six physical currents, including every actual scalar ratio
needed to put them over that same reference, must still be proved.

## 7. What this does and does not settle for the original Ward condition

The original mass is the fixed quotient

\[
 \mathfrak m=
 \frac{s_2\tau_1-s_1\tau_2}{c_1\tau_2-c_2\tau_1}.
 \tag{35}
\]

All six original amplitudes contain the same physical partition
function. Therefore their common factor cancels identically in
(35), as already recorded in the earlier physical comparison notes.
The same is true for replacing all six raw amplitudes by their
quotients by \(H_{\rm lift}\). The current determinants acquire the
same squared scalar; their derivative Wronskian acquires its fourth
power, with the scalar derivative cancelling exactly.

The new input is (13)--(20), (25)--(28), and the actual all-degree
terminal result (31)--(34). They supply complete raw coefficient,
compact-complement and marked-response upper bounds without a
retained Gaussian volume penalty or an inverse physical matrix.
They allow a Ward comparison to work with raw determinants instead
of imposing an unnecessary quantitative lower bound on the common
physical partition function.

They do **not** supply a nonzero lower bound for
\(c_1\tau_2-c_2\tau_1\), a sign for the fixed-output numerator slope,
or a small relative error at the scale of those quantities.
Equation (20) shows explicitly why a fixed absolute lifted-scale
error may still be insufficient. The conditional identity-center
moments in the companion note apply only on its admitted coarse
domain; integrating the remaining coarse complement is a separate
obligation. Iterated input membership, the required growing
history, both coupling faces and the original current determinant
margin remain required by frozen B08.

## 8. Reproducibility and scope of the finite check

Run `python verify_complete_physical_saturation.py --check` from
this directory. The verifier checks exact source-byte identities;
rational contraction identities and positive semidefiniteness in
a nonnormal charge-compatible fixture; the complete source
polynomial with all retained generators saturated; the oriented
factor \(3^{-6V_c}\); the original-original contact; mass-mark
identities; and sharp full-matrix examples for the exponent in (20).

The written operator proof is the volume-uniform argument. The
finite algebra fixtures are not asserted to be actual Wilson gauge
configurations and do not replace that argument. No numerical fit,
physical-sector selection, source deletion or low-degree
replacement is used to infer a uniform theorem.
