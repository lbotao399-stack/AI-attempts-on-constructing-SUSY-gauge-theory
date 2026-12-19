# Exact pressure obstruction for the physical collision gate

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap unrestricted normalization. OpenAI Codex `/root`, 19 December
2026, continuing PR #641.

**Status.** The data of the entire integrated physical strength polynomial --
pressure, mean count, susceptibility and full count distribution at every
strength -- together with the circle/quartet axioms do not determine the
same-quartet collision of #641. An exact circle/quartet pair has identical
strength polynomials but collision values on opposite sides of the sufficient
threshold one. The missing datum is precisely the complete-law variance of
the conditional mark, including every discarded conditional mean. No
interacting gauge realization, C14--C18 gate, continuum limit or score is
claimed.

## 1. What pressure determines and what it does not

At scalar strength `0<u<=1`, retain the complete physical endpoint notation
of #641. For a gauge sample with quartet defects `x_i`, let

\[
 m=\sum_i x_i,
 \qquad c=\sum_i x_i^2.                                  \tag{1}
\]

Write `Z(u)` for the integrated nonnegative strength polynomial and

\[
 d(u)=u\partial_u\log Z(u).                               \tag{2}
\]

The complete selected count `J` satisfies

\[
 E_uJ=d(u),\qquad \operatorname {Var}_u(J)=u d'(u).       \tag{3}
\]

The exact collision identity of #641 is

\[
 E_uc=d(u)+\operatorname {Var}_u(m)-u d'(u).              \tag{4}
\]

Thus even exact knowledge of `Z(u)` leaves `Var_u(m)` undetermined. The
example below shows that this is not merely a formal possibility.

## 2. Two laws with the same polynomial at every strength

Fix `n=8` physical quartets. The remaining `l-n` quartets, if present, have
pre-step squared singular value one and contribute the factor one.

**Law A.** There is one algebraic endpoint sample and every active pre-step value is

\[
 v_i={1\over2},\qquad 1\le i\le n.                       \tag{5}
\]

**Law B.** There are `2^n` algebraic endpoint samples indexed by
`v=(v_1,...,v_n)` in `{0,1}^n`, each with base weight `2^{-n}`.

Both laws have exactly the same integrated polynomial:

\[
 Z_A(u)=\left({1+u\over2}\right)^n,
\tag{6}
\]

and independence of the binary base weights gives

\[
 Z_B(u)=2^{-n}\sum_{v\in\{0,1\}^n}
        \prod_i[v_i+u(1-v_i)]
       =\left({1+u\over2}\right)^n.                       \tag{7}
\]

Consequently every coefficient, pressure derivative and count probability
is identical. Put

\[
 p={u\over1+u}.                                           \tag{8}
\]

For both laws the complete count is exactly `Binomial(n,p)`, so

\[
 d(u)=np,qquad u d'(u)=np(1-p).                          \tag{9}
\]

The equality of the full count law is stronger than equality of the first
two pressure derivatives.

## 3. Opposite collision conclusions

In Law A every conditional quartet defect equals `p`. Hence the mark is the
constant `np` and

\[
 \operatorname {Var}_{A,u}(m)=0,
 \qquad E_{A,u}c=np^2.                                   \tag{10}
\]

In Law B each conditional defect is zero or one. Under its endpoint law the
number of defects is `Binomial(n,p)` and the conditional count is
deterministic. Therefore

\[
 \operatorname {Var}_{B,u}(m)=np(1-p),
 \qquad E_{B,u}c=np.                                     \tag{11}
\]

At `n=8`, `u=1/3`, one has `p=1/4` and

\[
 d_A=d_B=2,qquad u d_A'=u d_B'={3\over2},               \tag{12}
\]

but

\[
 E_{A,u}c={1\over2}<1,
 \qquad E_{B,u}c=2>1.                                   \tag{13}
\]

Thus the #641 sufficient collision gate holds for Law A and fails for Law B,
although their full integrated strength polynomial and complete count law
are identical. This does not contradict their identical vacancy ratio:
the collision gate is sufficient, not necessary.

Both fixtures lie in the terminal circle/quartet algebra. For a defect
`x in [0,1]`, use on its quartet the diagonal circle block with two copies of
`sqrt(1-x) exp(i arccos sqrt(1-x))` and two conjugate copies. Then
`1-Re A=x` on that quartet. Law B includes exact zero quartets on samples
with `v_i=0`; positive strength keeps their endpoint factors nonnegative.
No claim is made that either finite mixture is the pushforward of the
interacting gauge law.

## 4. Exact handoff

An argument using only pressure or count-susceptibility data and the
circle/quartet axioms cannot prove the collision gate, even if those data are
exact for every strength. Additional physical gauge-law information could
distinguish the two algebraic laws. The missing estimate is

\[
 \boxed{\quad
 \operatorname {Var}_u(m)<u d'(u)+1-d(u).
 \quad}                                                     \tag{14}
\]

For every physical conditioning sigma-algebra `G`, this is precisely

\[
 E_u\operatorname {Var}_u(m\mid G)
 +\operatorname {Var}_u(E_u[m\mid G])
 <u d'(u)+1-d(u).                                         \tag{15}
\]

The second term is the variance of the discarded conditional mean and cannot
be inferred from the first. A one- or two-loop calculation may supply the
right side through the complete strength response, but it must separately
control both terms on the left with a bounded nonlinear remainder. The
adjoint thermal chart of #640 controls the discarded bad-region mark; it does
not imply (15).

Exact and accidental kernels, thermal mechanisms that drive a quartet low,
charged saturation and every image multiplicity remain inside `m` and its
variance. Common body zeros have zero endpoint-law weight. Independent
insertions saturating them are outside this endpoint-body statement. No
topology component, charge, source or route is pooled.

The extensive clipped-pressure error cannot control (15): the counterexample
has *identical* pressure, not merely a small pressure difference. A cyclic
bound of order `beta^(-3/50)` on both variance terms would preserve the
translated gain. A persistent noncontact variance at fixed relative strength
still needs at least `beta^(3/50)` cyclic growth to defeat it.

## 5. Reproduction

Run

```sh
python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_collision_pressure_obstruction_dec19.py
```

The checker verifies coefficientwise polynomial equality, all count
probabilities, pressure derivatives, endpoint mark variances, collision
values, circle/quartet realization, the exact #641 identity and the
opposite-threshold fixture using rational arithmetic. These are algebraic
checks, not an interacting gauge quadrature.

## 6. Independent review

- Technical review: OpenAI `/root/identity_collision_technical`, distinct
  from the author, verified coefficientwise polynomial equality, endpoint
  reweighting, the full binomial count law, both mark variances and
  collisions, the #641 identity, circle realization, handoff inequalities
  and all 7,692 checker cases; final pass.
- Scope review: OpenAI `/root/identity_collision_scope`, distinct from the
  author, required and checked the restriction to polynomial data plus the
  circle/quartet axioms, algebraic-sample wording and the explicit allowance
  for additional physical gauge-law information. It also checked the single
  source, no probe substitution, kernels, conditional resonance/charge,
  images, common zeros, no pooling, nonduplication and non-scoring status;
  final pass.

