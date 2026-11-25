# Coarse and bare coupling differences along the October shooting interval

Use two successful trials of the same campaign on the same finite torus. For their inverse couplings at level $s$ write $\beta_s$ and $\beta'_s$, with coarse separation $\delta=\beta'_0-\beta_0$. In the source's step recursion the common entry $\mathrm{kin.alpha}(N,s)$ cancels. The exact identity at every level $j\le N$ is

$$
\beta'_j-\beta_j-\delta
=-\sum_{\substack{0\le s<j\\\mathrm{blocking\ steps}}}
\bigl(\mathrm{owed}'(s)-\mathrm{owed}(s)\bigr).
$$

The source's norm $\mathrm{weightA}$ measures differences of the coupling coordinates and activities of the two histories. Its global comparison and per-step inequalities give

$$
\mathrm{weightA}\le\frac{2|\delta|}{\mathrm{brace}(0)},\qquad
|\mathrm{owed}'(s)-\mathrm{owed}(s)|
\le4\,\mathrm{stow}(s)\,\mathrm{weightA},\qquad
\sum_{\substack{0\le s<j\\\mathrm{blocking\ steps}}}\mathrm{stow}(s)
\le\frac{\mathrm{brace}(j)}{128}.
$$

Here $\mathrm{brace}(j)=\widehat\beta_j^{-1/32}\widehat\beta_j$ in the prescribed tuning coordinate, where $\widehat\beta_j$ is the schedule's positive reference inverse coupling. Hence

$$
\left|\beta'_j-\beta_j-\delta\right|
\le\frac{\mathrm{brace}(j)}{16\,\mathrm{brace}(0)}|\delta|
=\frac{1}{16}\left(\frac{\widehat\beta_j}{\widehat\beta_0}\right)^{31/32}|\delta| .
$$

At $j=N$ both inverse couplings are bare inputs of their Wilson measures. The source permits both coarse targets to range over its entire closed shooting interval. [Finite comparison](OctoberTuningSeparation.lean) · [Original estimates](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/FullVolume/Gain/Cannon.lean) · [Global comparison](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/FullVolume/Gain/Resolve.lean)
