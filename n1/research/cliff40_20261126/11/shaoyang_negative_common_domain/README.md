# A radius-preserving signed defect budget with finite-rank saturation bounds

Task #145 (`cliff40-11`), C14 interface to #14; Wilson–Majorana.
Human operator: Guo Shaoyang. Author: OpenAI Codex (GPT-6).
Branch: `shaoyang-susy-20261201-05`; exact input/main:
`e071c72aa4c73ff5faa50a160e38365ca1f70cc9`.
Output scope is this directory; no ownership, score, regulator or registry change.
Independent review is recorded separately. Lean: not run; no formal claim.

## Actual trajectory and shared measure

The existing `stage45_october_conditional_mass_sign_20261128/conditional_mass_sign.md`
(filename resolved in the manifest) proves a fixed-depth, identity-terminal
conditional scalar root m(k,N,g)=-alpha_k g²+O_k(g³+exp(-c_k N)). It does **not**
identify the unconditioned physical Ward root. We evaluate every quantity below
at that same mass when using that theorem. No substitute positive mass, Gaussian
law, changed gauge density, or rescaled physical source is used.

Let dγ be the full positive tagged compact history gauge density, with its exact
kernel denominators and endpoint orbit variables. Let A=C M be its actual 2n by
2n skew internal fermion matrix and p its oriented real vacuum Pfaffian. Fix the
original ordered canonical sources and their already declared weight r; write
p_I for the undivided Berezin coefficients. Set

    M_r = max_I r^|I| |p_I|,     Z = integral p dγ.

The empty coefficient belongs to this maximum. All matrices and sources are at
the SAME mass, terminal chart, coupling and source radius. For the unblocked
canonical h=2 convention of `stage45_20261128/signed_schur.md`, r=1/2.
For the fixed-depth clipped theorem use its admitted r_k; identifying r_k with
1/2 without verifying its row bounds is not allowed.

## 1. Exact two-budget identity, without a good-event threshold

Use the positive clipped comparator p_c and ν_c=p_c dγ/Z_c from
`stage45_october_clipped_sources_20261128/clipped_ordered_sources.md`.
Define the three dimensionless quantities

    a = E_c |p|/p_c,
    s = E_c (M_r-|p|)/p_c,       b = 2 E_c (-p)_+/p_c.             (1)

For Z≠0 the quotient below is defined, and exactly

    Z/Z_c = a-b,     integral M_r dγ / Z = (a+s)/(a-b).           (2)

Consequently independently certified bounds a>=a0>0, s<=s0, b<=b0<a0 give

    integral M_r dγ / Z <= 1 + (s0+b0)/(a0-b0).                 (3)

Proof: p=|p|-2(-p)_+ and M_r=|p|+(M_r-|p|); integrate. The last expression
is decreasing in a and increasing in s,b. This separates source excess at
zero/near-zero or near-saturated fibers from sign cancellation. At a zero
p=0 the saturation contribution remains in s; it is NOT charged to b.
No division by the actual p occurs. Arbitrary bounded gauge spectators with
pointwise dual budget sum_I r^(-|I|)|f_I|<=1 obey the same bound.

This is sharper information than a bad-event probability: a sign-good but
near-zero fiber can have large s, whereas a negative fiber with no source
excess has s=0 but b>0. Neither error may replace the other. The unmodified
signed denominator is retained. Equation (3) is a numerically testable
conditional bound, not a computation of these integrals in the physical law.

## 2. Non-small perturbations: a finite-rank, degree-truncated invoice

At each history put Δ=A-A_c. Suppose the clipped covariance obeys
||A_c^(-1)||<=H. Its oriented p_c is positive. Let d_1,...,d_q be the
nonzero paired skew singular values of Δ (rank 2q). Define elementary
symmetric polynomials e_j(d), with e_0=1. For any specified 2k canonical
source coordinates,

    |p_I|/p_c <= H^k sum_{j=0}^{min(q,n-k)} H^j e_j(d).          (4)

For actual linear rows l_i replace the right side by its product of row
norms. This keeps each original row and source tag. Direct external contacts
must be convolved with their exact polynomial, not omitted or identified
with a change of radius.

Proof: unitary skew congruence puts Δ into q two-coordinate blocks of sizes
d_j. Its exterior exponential is the product of q factors, each consisting
of 1 and one decomposable pair. For a subset J of pairs the clipped Wick
expectation, together with the 2k original rows, is at most H^(k+|J|)
times the product of row norms, by the exterior Gram determinant bound for
a skew contraction. Unitary congruence rows have unit norm. Terms with
k+|J|>n vanish in the original 2n-dimensional exterior algebra. Sum over J.
No smallness condition on H d_j is used and the series is finite.

The vacuum perturbation obeys

    |p-p_c|/p_c <= product_j(1+H d_j)-1 =: v.                   (5)

For canonical sources, an explicit same-radius envelope invoice is

    M_r/p_c <= B_r := max_{0<=k<=n}
        (r² H)^k sum_{j=0}^{min(q,n-k)} H^j e_j(d).             (6)

Thus a>=1-E_c v, b<=2 E_c[v; p<0], and s can be estimated separately
using (6) or direct undivided minors. The full-saturation coefficient is
exactly of modulus one, irrespective of A; one can substitute that exact
weighted value r^(2n)/p_c for k=n in (6). At q=0 the canonical radius test r²H<=1 is explicit.
If it fails, we keep its factor in (6), rather than silently shrinking r.
For a sparse rough collar q is at most half the rank bound in the inherited
clipped theorem. Formula (4) replaces its exponential pair invoice by a
finite elementary-symmetric invoice, truncated even further near saturation.
It is useful when the perturbation is not small. It does not itself prove
that its expectation is small on the tuned trajectory.

## 2b. An inverse-free weighted low-mode supplier

Let σ_1>=...>=σ_n>=0 be the paired singular values of the actual skew A.
The singular values of A repeat in pairs. Exterior-power compression of a
2(n-k)-coordinate complementary principal minor gives

    |p_I| <= product_{j=1}^{n-k} σ_j.

Taking all source degrees at the unchanged radius therefore yields

    M_r <= S_r := product_{j=1}^n max(σ_j,r²),
    s <= E_c [(S_r-product_j σ_j)/p_c].                         (7)

Indeed |p|=product σ_j and maximizing the degree bound selects precisely
those pairs with σ_j<r² for removal. No inverse or lower cutoff on σ_j
is introduced. At an exact zero the expression stays finite and retains
the fully saturated r^(2n) contribution. For nonzero σ_j this can also be
written |p| times [product_{σ_j<r²}(r²/σ_j)-1], but this divided expression
is not used at zeros. Equation (7), together with the independent sign
budget in (1), is a concrete weighted low-mode criterion for (3).
It is basis-independent and can be very expensive in large dimension;
it is not asserted to be a sharp bound on the canonical coordinate maximum.
The exact test checks (7) after nontrivial rational orthogonal mixing of
zero and near-zero pairs, at every even source degree.

## 2c. Keeping actual source maps and contacts in the invoice

For the exact finite source/contact dictionary write q_J(U)=sum_I T_JI(U)p_I(U).
Here T includes the literal repeated blocking rows, physical field rescalings,
quadratic/mixed contacts and insertion collisions; a direct-forest map may not
be substituted for it. Expansion in the original exterior basis is finite,
even when a repeated insertion gives zero. At any specified output radius ρ,

    K(U;r,ρ) = max_J ρ^|J| sum_I |T_JI(U)| r^(-|I|),
    max_J ρ^|J| |q_J(U)| <= K(U;r,ρ) M_r(U).                  (8)

This is just the weighted matrix row-sum bound; it requires no inverse of A.
Consequently the normalized coefficient maximum is bounded by
E_c[K M_r/p_c]/(a-b), with the SAME vacuum Z as before. If K<=K0 on the
whole domain, (3) is multiplied by K0. Otherwise K stays inside that
expectation: it cannot be replaced by its good-field value. Set ρ to the
already required radius before testing this condition. Equation (8) specifies
where the uncomputed full physical source-transport budget enters; it does
not assert it finite uniformly in depth or physical resolution. Saturated
minors and all contacts remain in the exact finite dictionary.

## 3. Common-domain condition and remaining physical supplier

The common admissible domain consists of the inherited fixed-depth mass and
terminal-curvature rectangle, the actual scalar root inside that rectangle,
the unchanged row/contact source radius, and the numerical inequality
b0<a0 in (3). All expectations use the same ν_c at that root. The inherited
small-volume clipped tail gives a way to bound (5); this packet additionally
permits direct separate s and b invoices. At g²=K/log N the inherited
volume-tail condition still needs c/K>4 and explicit constants. Neither the
root theorem nor a Gaussian reference probability supplies them.

The physical unblocked envelope uses its own p and dγ, with r=1/2. Identity
(2) applies there if a positive reference is supplied, but the conditional
root and clipped-history bounds cannot be transferred to it. Existing exact
logarithmic-mass homogeneous negative-Pfaffian examples refute pointwise
positivity on all allowed fields, not an integrated bound: their gauge
cost is not a probability. Our replay checks their derivative certificate,
not the entire asymptotic theorem. No C14 closure or cutoff-uniform claim.

## Deliverables and next step

`verify_budget.py` checks exact ordered complementary minors, including zeros,
negative Pfaffians, non-small perturbations and full saturation; it also shows
that separate positive comparisons cannot certify a cancelled denominator.
`results.json` and `RECEIPT.md` give executed commands, outputs and SHA pins.
The next supplier is a certified joint upper bound for s,b and lower bound
for a under the actual clipped law at m(k,N,g), with the original source
rows and contacts. Sampling without error control is not such a certificate.
