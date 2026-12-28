# Closing the shooting interface without changing scale or mass condition

All statements below are abstract implications, not interacting suppliers.
Depth is `d`; `N` denotes the original physical lattice size in Cliff40-13
(24), not depth. Coupling convention matters: N14's beta is `g^-2`, whereas
Cliff40-13 (1) uses `4/g^2`. For comparison denote the former `b` and the
latter `B=4b` **only when a same-law matching actually identifies them**.
Then coupling windows, targets and drifts multiply by four; derivatives
transform by the chain rule. Neither equality of blocking laws nor equality
of their extracted output coordinates follows from this unit conversion.

## 1. Radius feedback: a sharp sufficient-budget feasibility test

N14 Lemma M and W6 Proposition 4.1 require, on the *entire* candidate
window `|mu_(k+1)|<=r`,

    |mu_k - z_k L_k mu_(k+1)| <= sigma_k(r),   z_k >= zminus_k > 0.

Suppose a supplier, including reset error, bounds
`sigma_k(r) <= a + b r + c r^2`, with `a,b,c>=0`, for every
`0<=r<=R`, uniformly in the prescribed coupling window and all admitted
histories. `R` is the common negative-mass/locality/source cap, not a free
optimization variable. Let `h=rho_k+a`, `q=zminus_k L_k-b`, and

    G(r)=q r-c r^2-h.

**Proposition 1.** Strict mass-face separation at level k is certified
precisely by `0<r<=R` and `G(r)>0` using this budget. If `c=0`, feasibility
is equivalent to `q>0` and `q R>h`; permitted radii satisfy `r>h/q`.
If `c>0`, feasibility is equivalent to

    q>0, D=q^2-4ch>0, R>rminus,
    rminus=(q-sqrt(D))/(2c), rplus=(q+sqrt(D))/(2c).

Permitted radii are `(rminus,rplus) intersect (0,R]`.

Proof: at the upper face `mu_k>=zminus L r-sigma(r)>rho_k`, and at
the lower face `mu_k<=-zminus L r+sigma(r)<-rho_k`. The remainder
budget is equivalent to `G>0`. Solve the linear/quadratic inequality.
For `h=0` the lower root is zero; `D>0` and `q>0` still give the correct
strict interval. Equality at a root gives no strict margin. The statement
is sharp for the budget: an abstract residual attaining its adverse bound
at either face saturates the inequality. Failure certifies failure of this
sufficient bound, **not absence of a root in the physical law**.

This closes a circularity in a naive use of W6: estimating sigma at a small
radius then enlarging the radius with `2(rho+sigma)/(zminus L)` is invalid
unless sigma is re-certified on the enlarged radius. A positive `a` and
`b>=zminus L` make every radius fail despite positive z. Even when feasible,
the factor-two choice can exceed the locality cap; strict separation needs
only Proposition 1, not that particular choice of margin.

For N14 shooting use `rho_0=0` and apply Proposition 1 successively to select
`rho_(k+1)`. Keep all its other hypotheses, notably the arbitrary-compact-set
advance and initial map. This gives a coordinate trail conditional on these
hypotheses. To access a *physical* root correction, one instead needs a
positive terminal mass interval or a separately proved admitted chart around
the coordinate trail; the singleton target `rho_0=0` supplies neither.

## 2. Original-scale interval propagation

On a fixed admitted history, assume certified real intervals
`z_k in Z_k=[zminus_k,zplus_k]` with `zminus_k>0` and
`e_k in E_k=[e_k^-,e_k^+]`, where

    mu_k=L_k z_k mu_(k+1)+e_k.

Starting from a terminal interval `I_0`, propagate toward bare scale by

    I_(k+1) = (I_k-E_k)/(L_k Z_k) intersect [-rho_(k+1),rho_(k+1)].       (1)

Division is interval division with a strictly positive denominator. Induction
proves enclosure for every history satisfying the premises. Intersections
can certify incompatibility if empty, but nonempty intervals do not certify
an admitted history: correlations and all coupling/source constraints remain.
The signed E intervals can improve the enclosure over symmetric sigma.
For a singleton coordinate trail `I_0={0}`, this does not add a physical root.

In the forward direction the exact pathwise identity is

    mu_0 = (product_(i=0)^(d-1) L_i z_i) mu_d
           + sum_(j=0)^(d-1) (product_(i=0)^(j-1) L_i z_i) e_j.          (2)

Empty product is one. Substitute the one-step recursion or induct on d.
An error at fine level j is multiplied by all *coarser* factors. Bounds on
z are used for interval products; z may depend on the history. Do not use
(2) to differentiate while holding such z fixed.

Suppose a same-law complete-source comparison at terminal scale supplies

    mathfrak m_N = zmatch_N mu_0 + R_N,     zmatch_N in [u,v], u>0,
    R_N in [rminus_N,rplus_N].                                          (3)

`zmatch_N` is the original-unit conversion of Cliff40-13 (21), **not** one
of the step z_k, and its physical scaling must be supplied. Thus

    mathfrak m_N in [u,v] I_0 + [rminus_N,rplus_N],
    N mathfrak m_N in N ([u,v] I_0 + [rminus_N,rplus_N]).                 (4)

At `mu_0=0`, a sufficient original-prescription bound is
`N max(|rminus_N|,|rplus_N|)->0`. For fixed pathwise coefficients, bare error tolerance is priced by
`N |zmatch_N| product L_i |z_i|` in (2), not by an unscaled remainder. This is coefficient bookkeeping, not a sensitivity
bound between histories whose z, e and zmatch may all vary.
The counterexample `R_N=1/N` has shrinking matching error but constant
physical residual. No logarithmic calendar or free z assignment repairs it.

## 3. Signed Ward intervals and conditional physical zero

Use exactly Cliff40-13 (2):

    Delta=c1*tau2-c2*tau1, P=s2*tau1-s1*tau2, mathfrak m=P/Delta.

With interval enclosures of all six **complete original transported** source
contractions on one common history family, form interval P and Delta using
outward arithmetic. A Delta interval excluding zero certifies its sign and
permits division. A modulus upper bound on Delta never does. Interval
dependency can make this sufficient test fail even if Delta is nonzero;
subdivide the same admitted domain or supply a sharper signed determinant.
A bound on the lifted body cannot replace the signed normalized sources.

**Proposition 2 (physical-root bridge).** Assume an admitted continuous
same-law chart `(B0,u)->history` on `{Bbar} x [-r,r]`, `r>0`, with
output coupling exactly B0 and terminal coordinate exactly mu_0=u, continuous
original source contractions, mapping to
bare masses inside the original interval `[-1/2592,1/2592]`, with its required
negative-mass locality and original source domains. Assume Z_N is nonzero,
Delta is nonzero throughout, and (3) holds on the chart with `zmatch>=u0>0`
and `|R_N|<=eta`. If `eta<u0*r`, the original physical Ward mass has a zero
on this fixed-output-coupling chart. Its output coordinate obeys
`|u_*|<=eta/u0`. All roots obey this bound; uniqueness requires a slope.

Proof: at `u=r` the mass is at least `u0*r-eta>0`; at `u=-r` it is at most
`-u0*r+eta<0`. Continuity and IVT give a zero. Equation (3) at the zero
bounds its displacement. No identity `u_*=0` is asserted. Original normalized
sources and denominator hypotheses are essential. For an actual family at
every cutoff these premises must be supplied at every cutoff with the
required common bounds. An exact physical zero automatically satisfies its
zero condition at that cutoff; uniform locality and trajectory control do not
automatically follow from existence.

## 4. Transversality targets without a global inverse assumption

On a bare rectangle `[B-,B+] x [m-,m+]` admitted for the same physical law,
let `C(B,m)` be the output coupling and `W(B,m)=mathfrak m_N`.
Suppose `C,W` are C1, `C_B>=a>0`, and `C(B-,m)<Cbar<C(B+,m)`
for all m. Then the IVT, strict monotonicity and implicit function theorem
give a unique C1 graph `B=b(m)` throughout the mass interval. This explicit
face test supplies global graph coverage; nonzero local Jacobian alone does
not. Preserve the original source determinant domain on the whole rectangle.

Given interval derivative enclosures A for C_B, H for C_m, D for W_m and
E for W_B, all valid on this graph (or rectangle), with A excluding zero
(intersect A with [a,infinity) using the proved lower bound), compute

    S = D - (H/A) E.                                                    (5)

If `inf S = kappa >0`, the graph Ward mass is strictly increasing, since
`dW/dm = W_m - C_m W_B/C_B`. Opposite signed endpoint intervals give
exactly one root. For any graph point m0, `|m*-m0|<=|W(m0)|/kappa`.
If interval D is positive but (5) crosses zero, fixed-bare-coupling slope
has not certified fixed-output transversality. All kernel, source, reference
and normalizer derivatives and Cliff40-13's explicit `-1/B^2` defect contact
must be retained in these intervals.

For a supplied terminal coordinate U, define the coordinate Schur derivative
`T=U_m-(C_m/C_B)U_B`. If its interval excludes zero, then
the exact derivative `(partial_U W)|C=s/t` belongs to the interval `S/T`,
where s and t are the exact Schur derivatives enclosed by S and T. This is
Cliff40-13 (20), now with computable sufficient tests. It is a **local**
coordinate statement unless a global admitted U-chart is separately supplied.
The reset trial Jacobian is a different derivative; triangularity of that
trial says nothing by itself about C_m of the full history.

## 5. Failed substitutions and next actual supplier

1. Iterating a fixed-radius residual bound: rejected by Proposition 1's
   linear-feedback counterexample in the verifier.
2. Coordinate zero plus an arbitrarily small unsigned matching error:
   `W_N(u)=u+2/N` on `|u|<=1/N` has no zero, despite unit slope and an
   error tending to zero. Enlarging to `3/N` only helps if that entire chart
   is admitted, not because an algebraic window can be drawn.
3. Removing N from the prescription: `W_N(0)=1/N` fails (4).
4. Invertibility without global coverage or signed Delta: rejected as premises
   by §§3–4, not repaired by the abstract reset theorem.

Next estimate: for each actual generated history in a common compact chart,
supply signed intervals for Delta and both coupling faces; radius-dependent
`a,b,c,R` from the complete interacting remainder; and the full matched-source
R_N with its original N scaling, plus the mixed derivatives in (5). No
interval in the verifier is represented as such a physical supplier.
