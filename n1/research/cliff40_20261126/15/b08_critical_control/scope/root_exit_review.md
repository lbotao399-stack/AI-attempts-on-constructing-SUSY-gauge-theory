# Distinct analytic review of the root-exit family

27 November 2026, America/Los_Angeles. Human operator: Li Botao.  
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/b08_connected_mass`.  
Reviewed construction: section 2, equations (1)–(5), of `source_scope_and_strategy.md`, developed by `/root` and `/root/b08_transport_closure`.

**Verdict: valid at its explicitly auxiliary scalar scope.** I did not develop this family. I authored the separate physical mass-response component; this review supplies no new physical-model assertion or score credit. The complete reviewed scope note has SHA256 `280f10490535b8bc56792e6b7033bfbd0055a585584f1588e2e5724ee3726446`; the accompanying snapshot separately pins section 2.

The original full-probe coefficient \(\beta_\chi>0\) is exactly the coefficient in equations (2), (3) and (8) of the copied compact Ward-root theorem, Git blob `8e02e5bcfed5d3b941a5ea8b4121582cc4758ed5`, immutable commit `43e9be571916c970549ea327bff3f362dd98b2b1`. I checked the complete copied bytes against its registered hashes and read those original statements. The counterexample does not replace that coefficient by zero or alter the signed cap \(\varepsilon=1/2592\).

For the displayed family, direct differentiation gives, for every integer \(q\ge1\),

\[
\widehat\delta_N=1,\qquad
\partial_mP_N=1,\qquad
\partial_\beta^qP_N
=2\varepsilon(-1)^qN^{-q}e^{-\beta/N}.
\]

Every mixed derivative with at least one mass and one coupling derivative vanishes, as does every mass derivative of order at least two. On the stated real domain, \(\beta_\chi/N^4\le\varepsilon\) gives

\[
|P_N|\le\varepsilon+\varepsilon+2\varepsilon=4\varepsilon,
\qquad
|\partial_\beta^qP_N|\le2\varepsilon N^{-q}.
\]

Thus equation (2) holds at every order. The family is entire in coupling and degree one in mass. No bound on the entire complex plane is claimed.

The unique zero has the displayed exact value

\[
m_{*,N}(\beta)=-\frac{\beta_\chi}{N^4}
                     -2\varepsilon e^{-\beta/N}.
\]

For \(M>\beta_\chi\), the stated threshold on \(\beta\) is exactly the condition
\(2\varepsilon e^{-\beta/N}\le(M-\beta_\chi)/N^4\), so the zero lies in \([-M/N^4,0]\) whenever that interval lies in the cap. The ordered limits follow from the exact inner-limit identities

\[
\lim_{\beta\to\infty}NP_N(z/N,\beta)
=z+\frac{\beta_\chi}{N^3},\qquad
\lim_{\beta\to\infty}N^4P_N(\zeta/N^4,\beta)
=\zeta+\beta_\chi.
\]

Their derivatives in \(z\) and \(\zeta\) equal one even before either limit. The error in the first inner-limit expression is exactly \(\beta_\chi/N^3\); the second has no remaining error. Both stated ordered limits therefore hold in \(C^1\) on every compact interval of their displayed coordinate, with the required nonzero mass shift retained.

For the running family, \(N\ge e^{K_0}\) gives \(\beta_N\ge4\). The inequality \(\log N\le\sqrt N\) holds on \([1,\infty)\): the difference has its minimum at \(N=4\), where \(2-\log4>0\). Hence the second stated threshold gives exactly

\[
\frac{\beta_N}{N}
\le\frac4{K_0\sqrt N}
\le\frac{\log2}{2},\qquad
2\varepsilon e^{-\beta_N/N}\ge\sqrt2\,\varepsilon.
\]

It follows that \(m_{*,N}(\beta_N)<-\varepsilon\). In fact every mass in the cap satisfies the stronger residual obstruction

\[
P_N(m,\beta_N)
\ge(\sqrt2-1)\varepsilon+\frac{\beta_\chi}{N^4}
>(\sqrt2-1)\varepsilon>0.
\]

Therefore no choice within this auxiliary cap makes \(NP_N\) tend to zero. This holds eventually for every fixed \(K_0>0\), including periods divisible by three; deleting countably many allowed coupling constants cannot repair it.

The construction proves only that the stated analyticity, upper response bounds, nonzero denominator, nonvanishing mass slope and ordered weak-coupling limits do not logically supply no-exit control on the running family. It does not realize the original six Wilson amplitudes or demonstrate physical root exit. Equations (1)–(5) need no finite checker: the calculations above establish them directly. No correction is required.
