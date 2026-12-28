# C14 P05: negative Pfaffian cancellation and the full source norm

Human operator: Guo Shaoyang. Authors: ChatGPT GPT-6 Astra Pro, root and
delegated agents named in each proof and review. This is a bounded C14
contribution; existing task owners, attribution, frozen scores and the
original physical regulator are unchanged.

## Input and scope

- Input main: e071c72aa4c73ff5faa50a160e38365ca1f70cc9.
- PR [#246](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/246):
  e5bb30e5900fd62b7ee42264d974b0359404d75d.
- Frozen rubric: b1ad828db63243a62941cc7416fe970710ffc654.
- Related existing work: issues #145, #14 and #119; no reassignment or closure.
- Branch: shaoyang-susy-pro-20261201-p05.
- Owned scope: this directory. The only shared generated change is its entry
  in n1/research/INDEX.md.

The measure throughout is the original compact-link Wilson gauge integral
with the original Wilson–Majorana matrix, periodic space, antiperiodic time
and all twelve Majorana coordinates per site. Positive comparison
Pfaffians use that same gauge weight. They are auxiliary references, not
replacement physical measures. The original source radius is retained;
exact zero modes and fully saturated coefficients are included. Throughout
this packet, the Pfaffian notation uses the inherited oriented normalization:
\(p(D)=\operatorname{Pf}(CD)/\operatorname{Pf}(C)\). This convention applies to
\(p,p_*,p_+\) and their source coefficients; writing a bare Pfaffian symbol
is shorthand for that normalization, not a change of charge orientation.

PR246 gives the exact cancellation identity, for one positive reference
\(p_c\),
\[
 a=\mathbb E_c(|p|/p_c),\quad
 b=2\mathbb E_c((-p)_+/p_c),\quad
 s=\mathbb E_c((M_{1/2}-|p|)/p_c),\qquad
 \frac{Z}{Z_c}=a-b,\quad \frac{Z_M}{Z}=\frac{a+s}{a-b}.
\]
Here \(M_{1/2}=\max_{I\ {\rm even}}2^{-|I|}|p_I|\), including the empty
and fully saturated source sets. The new main result directly bounds
\(a-b\) and \(a+s\), keeping their common reference.

## 1. A new integrated bound for all original sources

[The ramp-lift proof](ramp_lift.md) replaces the old large spatial
low-mode projection by a spectral ramp. For \(N\ge3,\ V=N^4,\ m=-t\) and
\(0\le t\le1/2592\), choose
\[
 9/16<\alpha<1,\quad c_0>0,\quad
 \frac{3}{4\alpha}+\frac1{c_0}\le\frac43,\quad
 \epsilon=c_0/V,\quad u=t+\epsilon,\quad
 B=2\bigl(u-(1-\alpha)W_{\rm sp}\bigr)_+ .
\]
For the associated \(p_*=\operatorname{Pf}(C(D_W(-t)+B))>0\) and
\(Z_*=\int p_*\,d\gamma\), define
\[
 E_N(t;\alpha,c_0)=
 \frac{24e^{3/2}}{5(1-t)}Nu
 \left(1+N\sqrt{\frac{\pi u}{20(1-\alpha)}}\right)^3.
\]
Then, in the **original interacting thermal integral**,
\[
 \boxed{\quad
 Z\ge e^{-E_N}Z_*>0,\qquad
 Z_M/Z\le e^{E_N},\qquad
 Z_{\rm abs}/Z\le e^{E_N}.
 \quad}
\]
In PR246's variables with \(p_c=p_*\), these are the usable inputs
\(a-b\ge e^{-E_N}\) and \(a+s\le1\). Equivalently,
\[
 \frac{\int(-p)_+\,d\gamma}{Z}\le\frac{e^{E_N}-1}{2},
 \qquad
 \mu_{\rm abs}(p<0)\le\frac{1-e^{-E_N}}2.
\]
For a complete original source polynomial \(Q\), including its actual
transport and contact coefficients, the same-radius statement is
\(\|\langle Q\rangle_{-t}\|_\rho
 \le e^{E_N}\|Q\|_{2,\rho}\).
No source degree or zero-mode stratum is omitted. This bounds the source
functional at the prescribed canonical norm; it does not independently
bound the complete physical source dictionary uniformly in scale.

Two ingredients make this a strict quantitative improvement of the
existing comparison: an exact all-\(N\ge3\) scalar Green bound
\(G_N\le3/4\), and a Riesz bound on the spatial ramp rather than a sharp
projection at the old threshold. The proof uses the original thermal
transfer and scalar eigenvalue min–max; it does not raise a noncommuting
operator-order inequality to a power.

### At the original \(N=432\) negative certificate's mass

The exact original mass is
\(t_0=9820671690445/10^{17}\), with \(0<t_0<1/5184\).
For \((\alpha,c_0)=(4/7,49)\), the per-pair source factor is
\(3135/3136<1\). [Exact rational evaluation](witness_budget.md) proves:

| Quantity | Certified value |
|---|---:|
| New exponent \(E_N\) | \(42.2963138369<E_N<42.2963138370\) |
| Published projection exponent at its prescribed reference | \(3503058.750<E_{\rm old}<3503058.751\) |
| Complete source norm and total variation | \(Z_M/Z,\ Z_{\rm abs}/Z<2.5\times10^{18}\) |
| Selected-reference denominator and average sign | \(Z/Z_*,\ Z/Z_{\rm abs}>4\times10^{-19}\) |

These are weak finite guarantees on actual integrals, not measurements.
The old and new auxiliary references differ. The certificate's mass is
not asserted to equal an unconditionally tuned physical Ward root.

## 2. Additional exact results and controls

| Result | New statement | Explicit limit |
|---|---|---|
| [Four-spin trace](spin_trace_bound.md) | A sharper low-four-singular-value factor \(\overline B_t=(4t+t^2)^{3/2}/(6\sqrt3)\), at most \(0.70721\) times the published factor throughout \(0<t\le1/2592\) | The actual negative-event weighted high determinant moment is still required |
| [Source Gram compression](source_gram_bound.md) | Every original source minor retains its own determinant attenuation; for \(J=I^c\), \(\lvert p_I(-t)\rvert/p_+\le\det((G_+^{-1})_I)^{1/4}[\det((G_-)_J)/\det((G_+)_J)]^{1/4}\) | \(G_\pm=D_\pm^\dagger D_\pm\); compress the full Gram matrix, and keep the source-dependent factor inside the maximum/integral |
| [Negative neighborhood](negative_neighborhood.md) | The original \(N=432\) certificate extends to a quantified open set of links and a mass interval, giving a strictly positive lower bound on the actual finite negative-sector integral | Its tiny Haar-weight bound gives no upper bound and no thermodynamic sign conclusion |
| [Method obstruction](scope_and_failed_routes.md) | Every admitted ramp comparison that pays the worst slice and occupation before gauge integration has \(N\log c_{\rm slice}>(27/8192)Vt^{5/2}\) for \(t>0,\ u\le1\) | This is a limitation of that comparison, not a lower bound on physical total variation |

The vacuum reflected determinant attenuation and its order-\(Vt\) short-walk
estimate are credited to the existing archive. The new Gram result keeps
the attenuation separately for every original source and verifies its
coordinate-complement bound. It does not relabel the known vacuum estimate.

## 3. Where this stops

The integrated bound improves constants substantially, but retains a
\(Vt^{5/2}\) term. If an admitted trajectory has \(t\) of order \(1/\log N\),
the available upper bound grows with \(N\). Parameter optimization within
this ramp family cannot remove the corresponding worst-slice cost. Neither
this packet nor the original pointwise certificate closes C14.

The next useful input is quantitative control under the actual interacting
law: the joint low spatial spectrum and occupation response, or the
negative-event weighted high determinant/source-complement moments. A
fixed-terminal conditional tuning theorem cannot supply these original
thermal expectations without a separate bridge. Exact zeros and complete
saturation must survive that bridge.

[Failed routes and the exact remaining quantities](scope_and_failed_routes.md)
state these boundaries and give the method obstruction's proof.

## Verification and review

All computations used CPU through the already authorized RDC connection.
No GPU or new machine was used. The proof scripts distinguish exact
certificates from display-only floating-point values and finite algebraic
negative controls.

Run from the repository root:
~~~sh
P=n1/research/cliff40_20261126/11/shaoyang_pro_p05_signed_control
python3 -I -B "$P/verify_ramp_lift.py"
python3 -I -B "$P/verify_ramp_at_witness.py"
python3 -I -B "$P/verify_spin_trace.py"
/tmp/shaoyang-susy-03-venv/bin/python -I -B "$P/verify_source_gram.py"
python3 -I -B "$P/verify_negative_neighborhood.py"
~~~

The source-Gram verifier uses SymPy 1.14.0; the other four use the Python
standard library. [RECEIPT.md](RECEIPT.md) records exact commands, results,
negative controls and repository checks. [manifest.json](manifest.json)
pins input objects and output hashes.

Separate agents reviewed each proof; the corresponding REVIEW files
contain their commands, reviewed hashes, objections and resolution.
These are independent internal AI reviews, not external human or formal
proof-assistant certification. The submission remains a draft for the
existing main process; no score, task ownership or merge gate is changed.
