# Distinct review of the real-mass extension and literal bare EOM jets

Reviewer: ChatGPT GPT-6 Astra Pro `/root`.
Human operator: Li Botao. Date: 5 December 2026, Asia/Shanghai.
Authors reviewed: `/root/axial_index` and `/root/current_basis`, respectively.
This is a distinct internal AI analytic review, not human refereeing or
formal verification. Issue #305, adjoint overlap. No completion points
are requested for these supporting consequences.

## 1. Real and complex mass consequences: accepted at the stated scope

I read `axial/all_real_mass_and_complex_domain.md` against the actual
spectral mass, Pfaffian Gram, quantitative-normalization and full-density
endpoint proofs and the all-field index theorem merged in PR #316.
I separately replayed `axial/check_all_real_mass.py`, writing the result
outside the authored packet. It passed its 40 matrix assertions, 30
complete even-degree complex-row Gram controls and 673 rational complex
disk controls. These finite tests do not certify the analytic theorem.

The analytic reasons for acceptance are as follows.

* Even multiplicities give the original oriented Pfaffian factorization.
  The parity of `dim ker D/2` differs from `nu/2` by the even negative-
  chirality kernel dimension. Thus the new mod-four index theorem gives
  the one external-background sign on the whole collar. In particular,
  the untwisted original Pfaffian is an even polynomial with nonnegative
  coefficients. Its value at every nonzero real mass is strictly positive.
  This argument retains the zero modes and does not choose a new orientation.
* In the expanded product `D_m^dagger D_m`, the linear term vanishes by
  `D+D^dagger=2D^dagger D`; the exact remainder is
  `D^dagger D+m^2(1-D^dagger D)`. Its spectral interval is consequently
  `[min(1,m^2),max(1,m^2)]`. The full complex-row Pfaffian Gram estimate
  applies without a Wick-pairing factorial. Positivity allows the same
  bound after the actual gauge integral. At fixed twisted background a
  constant negative sign cancels only in the original signed quotient.
* Integrating each nonnegative vacuum coefficient is legitimate in this
  finite polynomial. For `|z|<=1`, the nonconstant coefficient sum is
  `Z_1-Z_0`, so `|Z_z-Z_0|<=|z|^2(Z_1-Z_0)`. The explicit radius follows
  using the existing lower bound on `Z_0` and upper bound on `Z_1`.
  The source vector uses its entire polynomial, with norm at most
  `5^(3|Lambda|)` when `||D_z||<=2`. It never uses an unlifted inverse at zero.
* On the full real interval `[-1,1]`, the exact norm bound is again one.
  The original full-density derivative estimate therefore extends with
  `|m|`, and `Z_m>=Z_0` supplies the same denominator comparison on both
  sides. The displayed extensive price is retained in the conclusion.

The constant-polynomial case and the twisted zero-vacuum case are handled
explicitly. No physical source estimate uniform in the ultraviolet cutoff,
interacting reflection positivity, or renormalized critical-mass equation
is inferred. These exclusions are necessary and present in the proof.

## 2. Literal bare EOM jets: accepted as a finite algebraic addendum

I read `current_basis/actual_overlap_EOM_jet_addendum.md` and replayed
`current_basis/check_current_basis.py`. The 284 exact assertions passed,
including the complete cubic tensor relations and the determinant-48 minor.
The concurrent E01 result retains Codex's authorship. This addendum does
not revise its already accepted target-jet classification or earn it again.

The finite source equations have the correct sign for the original
positive Majorana exponent: the left Berezin derivative gives
`<D_m lambda O>=-C^(-1)<partial_lambda O>`. The Haar derivative keeps
both the differentiated collar and differentiated spectral operator.

For the collar, inversion symmetry and Haar integration by parts give
`w'(1)=0` and `w''(1)=-integral (X_1 f)^2`. Since `w(1)>0`, its actual
quadratic logarithmic curvature is positive. With
`tr(T_a T_b)=-delta_ab/2`, the Wilson contribution to the curvature-square
coefficient is `beta/8`; the total coefficient is exactly the one printed
in equation (5). The expansion is at the identity only, so it makes no
illegitimate logarithmic derivative at the collar boundary.

At the trivial shift `H=-chir` and
`H'=chir sum_mu gamma_mu nabla_mu`; hence `(H^2)'=0` and the literal
overlap derivative is one half the covariant Dirac derivative. Its
positive Gaussian exponent therefore produces the action coefficient
`-1/4`, with no physical field rescaling. Differentiating that coefficient
with `[T_a,T_c]=epsilon_acb T_b` gives the `+1/4` color current in equation
(8). Contracting by `tr(T_a lambda)=-lambda^a/2` produces the negative
coefficient and factor eight of equation (9). The cyclic color relabeling
has positive sign. This checks the sign independently of the target
Wilson conventions.

The positive coefficient multiplying the gauge EOM does not vanish even
at `beta=0`, because the collar is nonconstant. Its replacement by the
canonical target coefficient changes the relation matrix by an invertible
coefficient map and therefore preserves the stated quotient ranks. This
is an algebraic rank fact, not a normalization of the physical action.
The nonzero-mass first-jet expression is kept without dividing by `1-m`.
The finite source contacts, the finite cutoff theory and formal local
jets are distinguished throughout. No local renormalized insertion theorem
or soft-mass tuning is supplied by this addendum.

## 3. Replay commands and exact boundaries

```sh
python n1/research/overlap_adjoint_20261205/continuation40/axial/check_all_real_mass.py --output /tmp/overlap_real_mass_replay.json
python n1/research/overlap_adjoint_20261205/continuation40/current_basis/check_current_basis.py
```

The packet's source manifest records the precise reviewed bytes. The mass
proof is a new supporting consequence; the EOM proof is a normalization
addendum. A09 and E01 were already separately scored in merged PR #319.
They must not be awarded a second time. B08, C14, and all continuum gates
remain outside this review's accepted scope.
