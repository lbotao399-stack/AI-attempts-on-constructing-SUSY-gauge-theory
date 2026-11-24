# Exact measurable extensions for the auxiliary Gaussian variables

**24 November 2026. Human operator: Li Botao. Author: GPT-6 Astra Pro,
compact-complement agent. Parent: [Issue 27](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/27).**

The exact rough identity first integrates the original compact variables
and the remaining GOOD variables. It subsequently enlarges the latter
domain to all real Gaussian coordinates and expands its original GOOD
indicators. This note makes explicit which functions are used on that
auxiliary enlarged domain. It applies to both the complete analytic
first-step theorem and the all-depth component theorem.

The extension is a definition on auxiliary integration coordinates.
It changes no physical compact field, source coefficient, normalized
kernel or region label.

## 1. The original domain and a fixed rough set

Fix the exact set \(D\) of original compact bad cells. Their physical
variables retain their full principal coordinates
\[
                             |v_e|\le2\pi.
 \tag{1}
\]
The exponential coordinate boundary has Haar measure zero; its value
can be specified consistently without changing the integral. All
other physical variables are \(v_e=g\phi_e\), initially constrained
by the original cell indicators to \(|v_e|\le r\), with \(r<2\pi\).
The Gaussian variables introduced as dummies in the cells \(D\)
are not physical arguments of any factor.

Before expanding these original indicators, the exact remaining
Gaussian integral has the form
\[
 \int d\mu(\phi)\,
       \prod_{x\notin D}\mathbf1_{{\rm GOOD},x}(g\phi)\,
                 \mathcal I_D(v_D,g\phi;\text{all coefficients}).
 \tag{2}
\]
The compact integrations over \(v_D\), all independent forest Haar
variables, and every source coefficient remain in (2). The notation
\(\mathcal I_D\) here denotes the full already derived integrand,
not a factorization assumption.

Each primitive has an actual fine integration footprint: precisely the
fine variables on which its value depends. Its complete declared
support additionally contains all coarse mean, source and connecting
arguments. Only the actual fine footprint is used below. A remote
coarse argument or a declared connector does not create a new
integration variable or cutoff test.

## 2. Centered scalar corrections and the complete tail

For one actual \(Q_i\) or centered tail potential atom, let
\(A_i\) denote its entire coefficient-valued potential divided by
the appropriate power \(g^2\). Its proved individual envelopes hold
on the full physical principal domain of its fine footprint.
For fixed \(D\), define the real measurable indicator
\[
 I_{i,D}(\phi)=
 \prod_{\substack{e\ {\rm in\ the\ actual\ fine\ footprint}\\
                                e\ {\rm outside}\ D}}
                      \mathbf1_{\{|g\phi_e|\le2\pi\}}.
 \tag{3}
\]
Keep every variable in \(D\) as its original compact argument. Extend
the potential by zero when (3) is zero, and equivalently extend its
Mayer correction as
\[
 \widetilde A_i=I_{i,D}A_i,\qquad
 e^{-\widetilde A_i}-1
                         =I_{i,D}(e^{-A_i}-1).
 \tag{4}
\]
The right side is defined as zero outside the domain, so it requires
no evaluation of an unbounded principal-angle expression there.
The same fixed indicator multiplies every scalar, coarse Taylor and
Grassmann coefficient of this atom.

In particular the full centered tail keeps its stationary value
and homogeneous linear subtraction. On its original domain these
use the principal bound \(|v_e|<8\). Outside that domain their
extended coefficients are zero. Thus its complete globally bounded
budget \(g^6\) is a valid envelope on the *entire auxiliary Gaussian
space*. No linear principal-angle expression is silently assumed
bounded on all of \(\mathbb R^{732V}\).

The coefficient-energy envelope for a \(Q_i\) also remains valid
everywhere: it is the old bound where (3) is one and zero where
(3) is zero. Its original weak matrix and compact growth reserve
are unchanged.

## 3. GOOD factors and bounded compact restoration

The nonlinear positive GOOD gauge remainder, original Haar correction,
GOOD Majorana variation, and GOOD input-interaction correction have
their small envelopes on the product of actual GOOD footprint balls.
They may therefore be multiplied, as Mayer corrections, by
\[
 \prod_{e\ {\rm in\ their\ actual\ fine\ footprint}}
                               \mathbf1_{\{|g\phi_e|\le r\}}.
 \tag{5}
\]
Their original tag already excludes a physical bad cell from that
footprint. This extends them by zero outside their proved small
domain, without weakening any coefficient or energy estimate.
Their exact original all-degree analytic functions remain unchanged
on the domain where the unexpanded physical integral uses them.

Similarly a rough component's bounded scalar restoration factor
has its original \(0\le\text{factor}\le1\) bound on the full
principal domain of its actual variables. Extend that *factor*
by zero when one of its nonrough physical arguments leaves the
principal domain. Its bound by one then holds throughout the
auxiliary Gaussian space. This extension introduces no additional
positive quadratic matrix, rank charge, or rare test.

Globally defined reference inverses and source maps may retain their
actual globally bounded function values. For example the operator
at \(E_0e^{ig\phi\cdot\sigma/2}\) still has real compact link
arguments for every real \(\phi\). Where a fixed auxiliary
extension is used instead, it must preserve the actual reference
and Gram identities on the unexpanded domain (2); the construction
above only modifies the indicated scalar or coefficient insertions.

## 4. Exact cancellation and preservation of the complete norms

On the support of the unexpanded product in (2), all nonrough
physical fine arguments obey \(|g\phi_e|\le r<2\pi\).
Every indicator in (3) or (5) is consequently one. Therefore the
extended integrand agrees with the original integrand everywhere
contributing to (2).

Now expand only the original cell indicators by their exact identity
\[
 \prod_{x\notin D}\mathbf1_{{\rm GOOD},x}
   =\prod_{x\notin D}(1-\mathbf1_{{\rm BAD},x}).
 \tag{6}
\]
This expansion is performed with the *same* extensions in every term.
If a nonrough argument is outside its physical GOOD domain, the
sum of those terms is zero pointwise by (6). Hence the enlargement
and expansion preserve (2) exactly, coefficient by coefficient.
No estimate of separate terms is used to justify the cancellation.

The added indicators are real, bounded by one, and independent of
the coarse Taylor variables and of all physical sources. Thus:

- Each complete canonical coefficient retains its original compact
  supremum envelope before any coefficient sum or Gaussian norm.
- Each support and original exclusion tag is unchanged. Every added
  indicator uses a variable already in the actual fine footprint.
- Each positive matrix, rank charge and hard-test label remains its
  original one. The extension indicators are bounded multipliers,
  not new rare-event marks.
- The complete weak trace and strong cut estimates still apply.
  The Gaussian forest proof uses measurable activities and puts
  derivatives on its Gaussian density through the Hermite identity.
  It never differentiates these cutoff indicators.

The same construction with \(D=\varnothing\) is used for the all-GOOD
integral. Consequently both the full integral and its all-GOOD
comparison, as well as their complete normalized logarithmic difference,
are unchanged. All physical compact configurations, including rough and
topological ones, remain in their original integrals.
