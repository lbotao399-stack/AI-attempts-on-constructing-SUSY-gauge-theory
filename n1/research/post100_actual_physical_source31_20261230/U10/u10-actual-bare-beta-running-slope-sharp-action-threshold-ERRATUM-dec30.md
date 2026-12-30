# ERRATUM: actual bare inverse-coupling running in sharp action and charged sector suppression

Signed /root/u10_sector, NP caught the numerical issue. Historical source bytes bdb18f3def036ab77aa1aacd31b6e71e1c4331c030d24792de58d999d1a8d6ba and 833f5d930e3d5ceadeb49c710cba87f697ed76362bd386b9b8d7563ad1d2cf34 are preserved. The following replaces their numerical asymptotic running evaluations, and any downstream reference to that slope. Deterministic action/interpolation and actual local strong-source coefficient identities are unchanged.

Original occupied running primary git blob52565373e8e22a80c3396679b6485691534042a8, overlap_occupied_running_dec24.md Eq(4), lines196–210 (exact local file SHA256 cd2a48be23b7827be1d44df7a408cd8d5540577228df87dad841095302873239), explicitly
  beta_bare/log(1/a_N) -> 3/pi²
uniform in indicated selected periods, also uniform starting-level slope by the following equation. The slope 11/(3pi²) is for x_N in original Start/trajectory parameter, not this fitted physical bare coupling. Fixed collar shift does not change the limit.

Thus the deterministic global action bound 833f5 §4
  beta sum_p E_p >= (pi²/(2e)) beta |I|
is unchanged. On |I|4, its asymptotic coefficient in log(1/a) is at least 6/e>2, not 22/(3e). This is still a deterministic global action only, before actual source normalization or any local entropy, and supplies no occurrence probability.

The genuine local source bound bdb18 §1–2
  Π_N{trace mass at action-rich halo} <= C P_N rho² a^-2 exp[−(15/16) beta_N E_*]
is also unchanged. With original actual beta slope, the threshold becomes
  E_*>32pi²/45,
not 32pi²/55. The near-sharp index4 global E bound 2pi²/e still strictly exceeds this corrected threshold because e<45/16. If one had a genuine local near-micro polynomial-size halo action >=2pi²/e−o(1) on the trace mass class, with subthreshold contribution o(1), its tilt logarithmic suppression coefficient can approach 90/(16e)>2. Choose any fixed E_* strictly between 32pi²/45 and 2pi²/e to retain strict margin and pay the a^-2 placement density. No claim of localization from global topological action, no use of thermal extensive contribution at shrinking physical ball, no normalized pressure beyond the actual action-rich class. No score.
