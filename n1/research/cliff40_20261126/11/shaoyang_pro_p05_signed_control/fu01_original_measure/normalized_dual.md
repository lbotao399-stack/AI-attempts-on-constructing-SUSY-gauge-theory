# FU01: normalized conditional signed tests for the actual link law

Human operator: Guo Shaoyang. Author: ChatGPT GPT-6 Astra Pro, /root.
This integrates the new original-law construction in density_bounds.md
with the normalized reweighting question. It is not a finite surrogate
measure or a new claim that the required signed tails are small.

## 1. Fix the same physical witness before changing references

Use the original compact Wilson gauge action, thermal antiperiodic
Majorana seam, original oriented Pfaffians and source dictionary.
Let N>=3, V=N^4, m=-t, 0<=t<=1/2592. On the common #260 trajectory also
restrict t<=3/(25 log N) and beta=4 log N. These statements hold for every
mass in the intersection; they do not identify an unconditioned Ward root.

The physical numerator p=p(-t) is unchanged. Choose the positive auxiliary
mass s=t+4/V and p_s=p(+s)>0. For the complete original canonical envelope
at the unchanged source radius r0=1/2, put
$$
P=p/p_s,\qquad M=M_{1/2}/p_s.
$$
The source comparison in density_bounds.md proves
$$
-1\le P\le1,\qquad |P|\le M\le1,                         \tag{1}
$$
including every zero and saturated coefficient. Write the raw full physical
transport/contact envelope as mathcal M_T and its normalized version as
M_T=mathcal M_T/p_s. If it differs from the canonical envelope, use this
M_T inside the expectation; no bound M_T<=1 is inferred.

Write U=(eta,u), where u is one original link and eta all other links.
Let mu_s be the actual positive reference proportional to p_s exp(-beta S).
Its exterior marginal is denoted pi_s(d eta), and Q_eta(du) is the
original *pure Wilson* single-link heatbath with eta fixed. Define
$$
z_s(eta)=E_{Q_\eta}p_s(\eta,u),\qquad
d\nu=\pi_s(d\eta)Q_\eta(du),\qquad
w(\eta,u)=p_s(\eta,u)/z_s(\eta).
$$
Then
$$
E_\nu(w\mid\eta)=1,\qquad w\,d\nu=d\mu_s,\qquad
E_\nu(wP)=Z_{-t}/Z_s,\qquad
{E_\nu(wM)\over E_\nu(wP)}={Z_M\over Z_{-t}}.            \tag{2}
$$
The exterior law pi_s is the actual marginal, not product Haar or an
unweighted terminal law. It is an unpaid, explicitly retained part of
the supplier. Equation (2) does not replace the physical mass by s.

The all-field link theorem gives
$$
{\operatorname*{ess\,sup}_{Q_\eta} w\over
 \operatorname*{ess\,inf}_{Q_\eta} w}\le K=81            \tag{3}
$$
for every eta, beta>=0 and every stated t,N. The same normalizer z_s
appears at both endpoints. An unconditional safe interval is
1/81<=w<=81, but its endpoint ratio 81^2 loses information: the
*conditional* ratio in (3) is at most 81.

## 2. Use normalization without discarding the conditional ratio

For a probability Q, real bounded f and K>=1, define U_K^Q(f) as the
unique real u satisfying
$$
K E_Q(f-u)_+=E_Q(u-f)_+ .                              \tag{4}
$$
For a constant f the solution is that constant. The continuous left
side minus right side is strictly decreasing through its zero, so the
definition is unambiguous. This scalar is also characterized exactly by
$$
\mathcal U_K^Q(f)=
\sup_{\substack{v>0,\ E_Qv=1\\
                 \operatorname*{ess\,sup}v/
                 \operatorname*{ess\,inf}v\le K}}
                 E_Q(vf).                             \tag{5}
$$
This is an optimization over weights, not a probability approximation.

Proof. At u from (4),
$$
E_Q(f-u)+(K-1)E_Q(f-u)_+=0.
$$
If a<=v<=Ka, split the positive and negative parts to obtain
E_Q[v(f-u)]<=a{E_Q(f-u)+(K-1)E_Q(f-u)_+}=0.
Because E_Qv=1, this gives E_Q(vf)<=u.
Equality is attained by the normalized weight proportional to
1+(K-1)1_{f>u}; ties can be given either endpoint. Its normalizing
constant is retained, and the zero equation gives the same value u.
This proves (5), including atoms and constant functions.

Equation (5) is the normalized-box dual in the question after allowing
the conditional lower endpoint to vary while retaining its proven
ratio K. It is not valid to select two independent normalization
constants for the positive and negative sectors.

## 3. The exact scalar quantities still needed from the original law

Apply (5) separately under each actual Q_eta. With
$$
u_P(\eta)=\mathcal U_{81}^{Q_\eta}(-P),\qquad
u_r(\eta)=\mathcal U_{81}^{Q_\eta}(M-rP),
$$
the actual normalized w in (2) satisfies
$$
E_\nu(wP)\ge -E_{\pi_s}u_P,\qquad
E_\nu[w(M-rP)]\le E_{\pi_s}u_r.                         \tag{6}
$$
Thus the concrete sufficient certificate is
$$
\delta_N:=-E_{\pi_s}u_P>0,\qquad
E_{\pi_s}u_r\le0
\quad\Longrightarrow\quad Z_M/Z_{-t}\le r.             \tag{7}
$$
For the canonical envelope one can use the simpler sufficient input
delta_N>0 alone: by (1) and conditional normalization E_nu(wM)<=1,
hence
$$
Z_M/Z_{-t}\le1/\delta_N.                               \tag{8}
$$
The complete physical dictionary instead requires its actual u_r, or
a separately proved expectation of M_T. All selected source/contact
rows remain inside the expectation at their original radius.

The sign test u_P(eta)<0 is equivalent to
$$
81 E_{Q_\eta}P_-<E_{Q_\eta}P_+ .                       \tag{9}
$$
Requiring (9) for every exterior is stronger than (7), which permits
compensation between exteriors under pi_s. Neither condition follows
from the bounded likelihood ratio alone. No numerical or asymptotic
bound on delta_N, u_r or the moments in (9) is asserted by this note.

This identifies the missing quantity after an actual, volume-independent
local reweighting bound has been proved. It is a signed conditional
cofactor/heatbath quantity and an exterior expectation. A bare gauge
probability, an absolute Pfaffian envelope or an averaged source under
a different exterior law does not replace it.

The degree-eight polynomial moment formula directly gives, once the
actual cofactor coefficients are supplied,
$$
g(\eta)=\frac{E_{Q_\eta}p}{E_{Q_\eta}p_s}
       =E_{Q_\eta}(wP).
$$
It does not compute E_Q P=E_Q(p/p_s) by taking a ratio of moments.
The latter and the positive-part integrals in (4) are nonlinear
rational-function integrals. Thus signed polynomial moments alone
do not supply u_P or u_r. Controlling the true E_pi_s g is a separate,
potentially sharper alternative to the range-only sufficient test (7);
the same physical exterior law and source-excess integral remain.

## 4. Why the two available conditionings cannot be interchanged

conditional_split.md uses the sigma-field of one spatial slice.
After integrating the rest, the original vacuum marginal is nonnegative:
(E[P given the spatial slice])_-=0. This does not say that
E[P_- given the slice] vanishes. Its physical removed-slice weight has
essential range N^(24N^3) at beta=4 log N.

Here the link reference has conditional ratio at most 81, but conditions
on *all other links*. Its conditional signed vacuum has not been proved
nonnegative. These are different sigma-fields and different positive
reference disintegrations. The first positivity theorem cannot be
inserted into (9) merely because both formulas are conditional
expectations. This would omit the physical outside integration.

Likewise, pi_s already contains the other links' fermion correlations.
Iterating (3) across 4V links does not eliminate those correlations or
produce an independent product reference with a constant cost.
A raw product of these bounds would cost 81^(4V), much worse than the
existing spatial ramp at small t.

The genuine progress is a local normalized interval and the precise
same-witness signed quantities (6)-(9). It does not establish a
volume-independent source ratio, improve the already-certified
global N=432 ratio numerically, locate the physical tuned mass,
or close C14.

## Inputs

- #256, 84406798eefa2d598621201d330361614a3e9d10:
  the original radius, all-degree cofactor lemma and scalar Green bound.
- #246, e5bb30e5900fd62b7ee42264d974b0359404d75d:
  separate signed cancellation and source-excess budgets.
- #260, cdb55837522bedf2bc352cfccf98e98823350bd8:
  PROOF.md sections 3.1-3.3, keeping law changes, compensated references
  and exterior normalization distinct.
- This packet's density_bounds.md and conditional_split.md:
  the actual original-law constructions to which the algebra is applied.

The scalar optimization proof is analytic and measure independent.
The physical applicability, constant 81 and full source bound are
checked independently with density_bounds.md. No finite toy or old
positive-box replay is used as evidence for the actual expectation.
