# Paired Wilson heat contribution to supersymmetry-assisted closure

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
`determinant_curvature` agent. 25 November 2026, America/Los_Angeles.
Issue 149 / Cliff40-15 / Wilson–Majorana / unchanged C15.
Input main: `aac65b7e7e20d09d761487254c62fb962c06301c`.

## Result

[paired_wilson_heat.md](paired_wilson_heat.md) proves the complete
Gaussian pairing identity with four gauge-vector coordinates, a
complex ghost pair, four Majorana spin positions and all three
adjoint colors. Its actual Wilson symbol has a sharp nonnegative
remainder, and the combined heat density has the explicit bounds
\[
0\le 3\int\frac{d^4k}{(2\pi)^4}
 [e^{-t\widehat k^2}-e^{-tF(k)}]
\le\frac{9\pi^2}{64e^2t^3},
\qquad
\lim_{t\to\infty}t^3\,3\int\frac{d^4k}{(2\pi)^4}
 [e^{-t\widehat k^2}-e^{-tF(k)}]=\frac9{64\pi^2}.
\]
The Brillouin domain in both integrals is \([-\pi,\pi]^4\).
Per physical volume, the first bound becomes
\(9\pi^2a^2/(64e^2t^3)\). Equation (16a) supplies a finite-volume
bound uniform in every flat holonomy. Equations (30)–(32) give
the explicit geometric multiscale budget.

The actual antiperiodic thermal grid remains distinct.
Equations (22), (25) and (26)–(27) bound its full heat-trace
difference and temporal-holonomy Hessian with cutoff-uniform
constants. No zero mode is deleted. The normal-square
relative logarithm uses a common positive spectral regularizer
and is not called a normalized physical partition.

The operator identity (3) holds for every compact gauge field
and keeps both noncommuting Wilson and curvature terms.
The continuum comparison retains the nonzero curvature logarithm:
the orbital coefficient cancels, the total coefficient is
\(-3/4\), pure Yang–Mills is \(-11/12\), and their ratio is \(9/11\).
This calculation is explicitly separated from the actual
finite-spacing gauge Hessian.

## First missing supplier

A paired local heat/resolvent estimate for the actual curved
generated operators, induced interactions, source transport
and tuned mass on one common compact domain. The packet
does not supply that estimate or complete C15. All physical
source obligations and the original Ward defect remain.

## Exact replay

From this directory:
\[
\texttt{python3 -I -B verify\_paired\_wilson\_heat.py --check}.
\]
The verifier uses Python and SymPy 1.14.0 with exact arithmetic.
The stored certificate is
[paired_wilson_heat_certificate.json](paired_wilson_heat_certificate.json).

Executed `--write` and `--check` successfully:

- 57 full noncommuting transported-word slots with a symbolic real mass.
- Full 12-by-12 vector and spin curvature matrices with 18 independent
  real curvature coefficients.
- All 1280 momentum blocks of the periodic and four antiperiodic
  \(4^4\) control spectra; 3072 spin-color coordinates per sign structure.
- 30 full trace-moment equalities between independent momentum and
  finite-path calculations, through moment five.
- Periodic minus thermal fourth full trace moment: \(4988928\).
- The corresponding second derivative in total temporal holonomy,
  normalized by the complete Majorana \(1/(4V)\): \(-3248\).
- Three exact winding-tail formulas and all displayed constants.
- Negative controls for the Majorana weight, ghost omission,
  both omitted commutators, and false equality after winding.

The period-four replay is an auxiliary exact finite control;
the analytic theorems include the original \(3\mid N,\ N\ge6\)
lattice prescription. No finite check is used as a proof of
interacting or cutoff-uniform closure. No Lean build is claimed.

A separately attributed same-model-family AI review is required
before research acceptance. It is not external human review.

