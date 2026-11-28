# Distinct review of the entire kinetic electric identity

29 November 2026, Asia/Shanghai. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/acceptance_audit`.
Author reviewed: ChatGPT, GPT-6 Astra Pro, `/root`.
Task `cliff40-15`, Issue 149, original Wilson--Majorana B08.3.
Input: `5adae318448dc7b80b2eb4d7273e38c138725f3f`.

**Decision: accept the exact full-source placement at its stated scope.
No additional completion credit follows.**

The frozen manuscript is `../exact_kinetic_placement.md`, SHA256
`e9f8d1749b1fddeccd31f37e01eeb3f70a2318e54cdce45e8b77e759cabed920`.
The adjacent receipt binds its checker, executed result, preserved
verification history and five actual input source blobs.

Before the manuscript froze, I pointed the author to the inherited
two-strip composition in the complete polynomial-response theorem and
requested that the remaining one-density hopping factor be explicit.
Those source and normalization checks are disclosed review contributions.
The full leading-link transport and assembled equation (10) were written
by the root author. The symmetric epsilon identity is attributed to
`/root/electric_estimate`, whose Lie signs I also checked. My separate
polar-commutator calculation is my own work and is not independently
certified by this review. The present paper does not require that
supplementary derivative theorem.

## 1. Canonical normalization and both boundary half-powers

I checked the conversion against the complete canonical source identity
at the immutable input. A potential transfer carries the original
factor `(2 kappa)^(-6N^3)`, and its two-step mark carries the square.
The kinetic primitive between the two transfer half-powers therefore
contains one such factor. The author's complete canonical density and
source conversion absorb exactly that factor. There is no remaining
source-dependent rescaling or missing Berezin normalization.

The two identities in equation (3) follow from the full polar
factorization, and give equation (4) with **both** kinetic transfer
half-powers. The use of an inverse transfer in the written polar
formula means only its inherited bounded unitary extension. It does
not posit a bounded inverse transfer on the original infinite
representation space.

The thermal composition is also correct. Placing the two-step mark
between the original powers `(t-2)/2` and `(N-t-2)/2` changes the
powers adjacent to its one-density primitive to `(t-1)/2` and
`(N-t-1)/2`. Its total transfer normalization remains the original
period N.

## 2. Exact leading link transport

The link matrix acts on the complete auxiliary fundamental index.
The density acts on the full original Fock index. They commute as
multiplication operators even though both depend on the same gauge
configuration. Neither commutes with the kinetic convolution in
general.

Using precisely that multiplication commutation in the two boundary
identities proves equation (5). Taking its adjoint supplies the right
boundary. Consequently the original full link-conjugated source has
the paired kinetic half-conjugations in equation (6), with the complete
one-density source between them and both outer half-powers retained.
The incoming orientation uses `U_b^(-1)` and its correct inverse on
the right. It is not replaced by the outgoing orientation.

Expanding the two original leading commutators subtracts the same
unconjugated complete mark twice with opposite signs. Their cancellation
is therefore exact. The remaining leading term is the first block of
equation (10). The fundamental color trace and all three color axes
remain. At no stage is a bare kinetic link identified with its own
polar conjugate.

All open fundamental and adjoint color outputs are handled in the full
kinematic space. Restricting an intermediate transfer to physical states
would invalidate this factorization; the manuscript explicitly retains
the full kinematic transfers and imposes the physical trace only after
the original complete contraction.

## 3. Every differentiated-density and score order

The inherited left and right Haar brackets have opposite signs. Their
complete Jacobi contractions are

\[
\begin{aligned}
\sum_{k,\ell}\epsilon_{k\ell j}
[L_e^\ell,[L_e^k,vF_m^{\rm can}[\lambda_b^j]]]
&=[L_e^j,vF_m^{\rm can}[\lambda_b^j]],\\
\sum_{k,\ell}\epsilon_{k\ell j}
[R_b^\ell,[R_b^k,vF_m^{\rm can}[\lambda_b^j]]]
&=-[R_b^j,vF_m^{\rm can}[\lambda_b^j]].
\end{aligned}
\]

The contraction uses the factor one half from antisymmetry and the
factor two from the full epsilon contraction. Expanding the outer
anticommutator then produces twice the original first-order derivative
term plus the displayed double commutator. Thus equation (9) is exactly
the standalone density derivative plus its full epsilon remainder,
with coefficient `1/beta^2`. The entire coherent coefficient is inside
each derivative; its cubic products have not been dropped.

For each centered score, moving the two outside kinetic half-factors
uses only the commutation of K with its one-bond score and Haar
generators. It gives, in order, score--source--left derivative,
left derivative--source--score, score--source--right derivative,
and right derivative--source--score. These are the four distinct
orders in equation (10). No score is commuted through the source.
Their overall coefficient remains `-1/beta`.

The inherited positive scalar `I_2(beta)/I_1(beta)+1/beta` remains
on the left of the full equation. Its absorption is prior work and
is not a second new calculation or award here.

## 4. Both coherent rows and domains

Since the original canonical rows commute with K, the annihilation
primitive is `c^j T` and the creation primitive is `T c^(j dagger)`.
Equation (12) follows by expanding each anticommutator in its original
order. Its retained `[D_i^j,T]` differentiates the whole density and
therefore retains its complete fermionic and cubic terms. The original
Majorana spinor dictionary is unchanged.

I checked the potentially unbounded inverse kinetic powers through the
paired factors in equation (14). A fundamental link changes its own
representation label by one. The full Bessel recurrence bounds the
relevant neighboring eigenvalue ratio by a linear function of that
label, while the remaining complete spectrum has factorial decay.
The two paired factors are consequently bounded Hilbert--Schmidt
operators at each fixed finite regulator. The bounded full source
multiplication may be placed between them. The same argument covers
the opposite orientation and the finite Haar and score products.
There is no least-eigenvalue or finite-representation hypothesis.

These domains justify extension of the exact identities from their
common dense core. They do not establish a cutoff-uniform relative
norm estimate for an arbitrary inserted column.

## 5. Physical scope and executed verification

Equation (13) retains the full electric-plus-magnetic current and its
actual physical partition. Its denominator is unchanged by the common
unitary. The one-density gluino source in equation (11) is a different
column; existing estimates for the full current cannot be applied to it
without checking their hypotheses. This limit is explicit in the paper.

The equation resolves the exact placement and its derivatives by
factor composition. It does not require differentiating the polar
unitary for these complete products, and does not assert that a
polar derivative vanishes in other uses. The remaining full symmetric
source, four score terms, leading physical readout comparison and
actual admissibility still need their quantitative proofs.

I replayed `verify_exact_kinetic_placement.py` with isolated Python.
All **3 primary groups / 97 exact assertions** passed at the frozen
manuscript hash. The fixture retains both gauge positions, all four
Fock occupations, all four coherent-order rows and both fundamental
indices. The complete enlarged link matrices have dimension sixteen.
It includes the original period-36 padding pair and exact negative
controls for omitted boundary factors, omitted hopping factors and
untransformed links. The arithmetic is rational or Gaussian rational.
The initial structural equality failure and exact expansion repair are
preserved in the author's history. My replay adds zero primary groups.

The finite checker supports the executed full auxiliary algebra. The
infinite-representation domain statement is the separate analytic
argument reviewed above. No original interacting gauge integral,
physical numerator sign, admissible mass sequence, formal proof-system
certificate or external human review is claimed.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/acceptance_audit`.
