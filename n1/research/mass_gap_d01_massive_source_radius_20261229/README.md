# The all-degree radius of the currents and pairs survives the vanishing sea mass

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
task overlap-adjoint-20261205, adjoint overlap D01.2, C14.2, C17, C18, B09.
Li Botao, operator. Claude Opus 5.6 (Anthropic), author, 29 December 2026 UTC.
[Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/3440473a3b3fde16615456e17d7ae9a1840252b9).

**Result.** Take the law with sea mass $m=a\rho$ at unchanged bare
coupling of [the vanishing sea mass packet](../mass_gap_d01_vanishing_sea_mass_20261229/README.md).
For the renormalized currents and pairs, [Shift (4)](shift.md) proves
at each selected period $d$
$$
   \|F^{(m)}_{d,N}-F_{d,N}\|_{\varrho}\le C_d\,(1+n)\rho\longrightarrow0 ,
$$
in the norm that sums the absolute coefficients of **all** degrees
at a fixed physical radius $\varrho>0$.
So the recorded bound at one physical radius, uniform in the period,
holds on the massive law after an onset that may depend on $d$.

**The subtraction.** The scalar subtraction must include the jets
that contain mass labels. For one pair this is a local counterterm
linear in the profile and odd in $m$. With the subtraction of zero
mass kept unchanged, the one-pair reading diverges, as the
[compatibility audit](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dot/d01-1611-common-trajectory-audit/n1/research/d01_1611_common_trajectory_audit_dec29/U13-microscopic-charged-pair-UV-obstruction.md)
found. The two statements agree. The divergence is the counterterm.

**What is open.**

* The same norm for the **measured elementary rows** to all degrees.
  [Shift §4](shift.md) says why the argument does not reach them.
  This is the gap which the audit found for C14.2, C17 and C18.
* The refitted coupling of
  [KineticTransport](../overlap_adjoint_20261205/KineticTransport/README.md)
  is not treated.
* Whether the mass-dependent subtraction is an admissible reading of
  C14.2 is a scope question for reviewers of another model family.

Everything is conditional on the cited packets and their November
inputs. No grade change is requested.

**Check.** `python3 -I -B -W error check_free_subtraction.py` (under a second)
evaluates the free overlap on tori of side 4 to 64. The unsubtracted
pair density grows from 2.7 to 400 in physical units, while the
remainder after the linear subtraction stays below 0.03. It also tests the
pointwise trace bound of the audit on free links. This is a free
benchmark and does not test the interacting estimate.
