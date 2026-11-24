# Strong compact coefficient envelopes for the stabilized reference

**24 November 2026. Author: GPT-6 Astra Pro, extraction agent.
Human operator: Li Botao. Task: Issue 27.**

This strengthens the order of supremum and summation in the existing
finite-support inverse construction. It applies to the complete
all-depth reference in
[global_stabilized_majorana_reference.md](global_stabilized_majorana_reference.md).
It supplies the individual compact coefficient envelopes required
before a Gaussian or Majorana tensor estimate. No scale trajectory is
asserted.

## 1. Strong input and complete finite blocks

Use the precise atom lengths, full complex accretivity `c`, radius
`rho`, exponent `beta`, and row budget `H` of
[finite_support_inverse_logarithm.md](../../stage35_followup_20261124/sources/finite_support_inverse_logarithm.md).
Strengthen its input budget by summing each individual coefficient's
supremum over all allowed real compact centers before summing atoms
and endpoints. For the stabilized reference this follows directly
from the complete path exponential majorants and the explicit
invariant potential polynomial in (12)--(14) of its proof. Those
majorants are independent of the real compact center.

Set, exactly as in that inverse construction,

\[
 \lambda=2H^2/c,\qquad q=\sqrt{1-c^2/(4H^2)},\qquad
 t_\ell=eH e^{-\beta\ell/2}.
                                                                  \tag{1}
\]

The stronger finite-block endpoint constant is

\[
 B_\ell^{\rm sup}
  =\frac{(2\ell+1)^4}{\lambda}
       \frac{1+11q+11q^2+q^3}{(1-q)^5}.                       \tag{2}
\]

Choose a finite integer `ell`, at least the lengths of all required
local atoms, such that

\[
 H e^{-\beta\ell}\le c/2,\qquad
                   t_\ell B_\ell^{\rm sup}\le1/32.
                                                                  \tag{3}
\]

This choice exists: the explicit prefactor in (2) grows as a fourth
power, while the factor in (3) decreases exponentially. After this
choice fix an integer `N>=1` with

\[
 (2N\ell+1)^4q^N\le1/32,
 \quad V_N=(4N\ell+3)^4,
 \quad s\le\rho/(48V_N),
 \quad
 0<a\le\min\{1,\beta/4,\log(4/3)/V_N\}.                  \tag{4}
\]

Retain all complete atoms of length at most `ell` in the finite
matrix `A_ell`; retain the entire remainder in `R_ell`. Put
`S=I-A_ell/lambda` and `T=lambda^(-1) sum_(n=0)^(N-1) S^n`.
The full block contraction is `||S^n||<=q^n`, uniformly in every
real compact center and the entire original complex polydisc.

For each separate endpoint block take its compact supremum at this
stage. There are at most `(2n ell+1)^4` endpoints. Cauchy's formula
in the common finite box then bounds every individual Taylor
coefficient; summing these bounds costs less than two, and the
support weight costs at most `4/3`. Consequently

\[
 \operatorname{row}_{\rm sup}(T)\le T_0:=\frac83B_\ell^{\rm sup},
 \qquad
 \operatorname{row}_{\rm sup}(S^N)\le\frac1{12}.
                                                                  \tag{5}
\]

The fourth-power identity used here is
`sum_(n>=0)(n+1)^4 q^n=(1+11q+11q^2+q^3)/(1-q)^5`.
The rooted bounds in (5) are at most `V_N` times their row bounds.
This is the same whole-block cancellation as the original proof,
but the endpoint count is taken after the individual compact
supremum. The smaller square-root endpoint bound is not used.

## 2. Entire long tail and explicit strong inverse bounds

The actual long atoms already have individual positive coefficient
envelopes. The original length argument therefore applies to the
strong norm without interchanging a supremum and a sum. It gives

\[
 \operatorname{row}_{\rm sup}(R_\ell)\le t_\ell,
 \qquad
 \operatorname{root}_{\rm sup}(R_\ell)\le J_\ell,
                                                                  \tag{6}
\]

where the explicit unchanged constant is

\[
 J_\ell=16eH e^{-\beta\ell/4}
       \frac{1+11e^{-\beta/4}+11e^{-\beta/2}+e^{-3\beta/4}}
            {(1-e^{-\beta/4})^5}.
                                                                  \tag{7}
\]

Use the exact identity

\[
 AT=I+E,\qquad E=-S^N+R_\ell T,
 \qquad A^{-1}=T\sum_{n\ge0}(-E)^n.                         \tag{8}
\]

Equations (3), (5)--(7) give

\[
 \operatorname{row}_{\rm sup}(E)\le\frac16,
 \qquad E_0^{\rm root}:=\frac{V_N}{12}
                              +(J_\ell+t_\ell V_N)T_0.
                                                                  \tag{9}
\]

After complete matrix multiplication, the conversion to scalar entries
costs at most 144 for the final block. Hence explicit strong scalar
coefficient row and rooted constants for the entire inverse are

\[
 \boxed{\begin{split}
 \Lambda_{\rm row}^{\rm sup}
     &=144\frac65 T_0,\\
 \Lambda_{\rm root}^{\rm sup}
     &=144\left[\frac65V_NT_0
                    +\frac{36}{25}T_0E_0^{\rm root}\right].
 \end{split}}                                                   \tag{10}
\]

All complete endpoints, spinors, colors, windings and source contact
contractions are present. Products unite actual supports at their
summed endpoint; every long remainder atom remains in (8).

## 3. Logarithm and source use

The same constants apply uniformly to the accretive homotopy
`(1-t)I+t L_j^+`, after replacing `H` by `H+1` and choosing its
common constants before `t`. Insert its strong inverse atoms in the
exact trace integral (15) of the stabilized-reference proof.
The factor `L_j^+-I` has the same individual path/potential envelopes,
so the resulting scalar logarithm also has individual compact
coefficient envelopes, with its constant and real positive branch.

For any full covariance quadratic or source contraction, use (10)
before summing its scalar coefficient envelopes or taking an `L^p`
norm. The independent analytic Majorana Gram argument uses its full
accretive row factorization. No inverse square-root estimate is needed
or inferred from this note.

This statement supplies the stronger envelope input. It does not
replace the exact scalar normalization, the physical source map,
the complete interaction, or the actual compact activity matching.
