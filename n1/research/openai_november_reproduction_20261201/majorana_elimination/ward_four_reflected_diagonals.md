# Four diagonal norms at the negative Ward endpoint

Task B08.3.3, [issue 107][issue]. Human operator Li Botao. Calculation by OpenAI Codex `scope_review`. Take the Wilson–Majorana auxiliary endpoint $m=-1/2$, $\beta=4\log N$, $3\mid N$, $N\ge36$. The transfer and spin identities below use the two complete clover sources in the original vacuum-normalized units. Thus $P$ below is the raw numerator divided by the square of the signed vacuum. [Original spin identity][spin]

At $j=N/3-1$, let $D_+,D_-$ be the electric and magnetic dominant readings, respectively, in spin $+$ and $-$. Let $U_\sigma$ be the other diagonal in spin $\sigma$. Use the [four-reading inequality (1)](ward_four_one_clock_diagonals.md#finite-period-inequality), with $A_\sigma=D_\sigma$, normalized decreases $x_\sigma,y_\sigma$ and lower bounds $X_\sigma,Y_\sigma$ for those decreases. In the proof below $h=N-2j$, $u=U_\sigma/D_\sigma$, $s=(U_{-\sigma}/D_\sigma)^{2/h}$ and $v=u^{1-2/h}(D_{-\sigma}/D_\sigma)^{2/h}$.

## Compact comparison at all periods

Assume that the four interacting readings, after division by **one common positive factor**, lie within $[2/3,4/3]$ times their four respective ordered compact reference values. Then
$$
 -\frac{P}{D_+D_-}\ge\frac{2582}{10^9}\quad(36\le N\le6000),
 \qquad
 -\frac{P}{D_+D_-}>\frac{182}{N^2}\quad(N\ge6000).
 \tag{2}
$$
For the finite range the [verifier](check_ward_four_reflected_diagonals.py) retains the four complete unmixed early sums before the ratio reduction in the [pinned two-clock verifier][donor]. The [receipt](ward_four_reflected_diagonals.json) encloses each of the twenty periods $36,39,\ldots,93$ and the four intervals $[96,128]$, $[128,192]$, $[192,384]$, $[384,6000]$ on their admissible periods. All cube membership, multiplicities, periodic photon and antiperiodic Majorana weights, the harmonic term, and the complementary shell enclosure are those of the [two-clock certificate][two]. Each value of $s$ is enclosed at the largest allowed $h$ since its base is below one. For upper bounds on $v$, the upper endpoint of $D_{-\sigma}/D_\sigma$ exceeds that of $u$, so the smallest allowed $h$ suffices. The verifier rounds the roots outward using integer powers.

For the infinite range write $A=1/2+w$ for the compact spatial Wilson mass, with $w=\sum_{i\;\mathrm{spatial\ axes}}(1-\cos k_i)$ and $k_i$ the centered spatial momenta. Write $E_{\rm f}$ for the positive Majorana pole energy, $x=(A-\cosh E_{\rm f})/\sinh E_{\rm f}$ for the spin factor, and $q$ for the largest absolute centered momentum label. For the same clover in the two spins the minority-to-dominant ratio of forward spin factors on a mode with $e^{E_{\rm f}}>A$ is
$$
 \frac{1+x}{1-x}
 =\frac{A-e^{-E_{\rm f}}}{e^{E_{\rm f}}-A}
 =\frac{\sum_{i\;\mathrm{spatial\ axes}}\sin^2 k_i}{(e^{E_{\rm f}}-A)^2}.
$$
The last step is the original Wilson dispersion relation. For $q\le Q=12,28$, $N\ge384$, $e^{E_{\rm f}}\ge2$, $\pi^2<10$ imply
$$
 e^{E_{\rm f}}-A\ge\tfrac32-60Q^2/N^2,\qquad
 N^2\sum_{i\;\mathrm{spatial\ axes}}\sin^2 k_i\le120Q^2 .
$$
The denominator in the spin ratio before squaring is at least $7/5$ for $Q=12$ and $7/6$ for $Q=28$. The reverse minority term has the forward dominant spin factor and carries the additional $e^{-hE_{\rm f}}\le2^{-h}$. Since $N^2 2^{-h}<1$ at 384 and decreases at successive admissible periods, it costs less than one forward dominant term after scaling by $N^2$. At $q=0$ the harmonic spin pair has exactly the same reverse suppression and zero forward minority.

For $q>28$ with $320q^2<N^2$, the same calculation yields $N^2(1+x)/(1-x)\le120q^2/(3/2-60/320)^2<320q^2$. At $320q^2\ge N^2$, multiply the absolute shell estimate for the minority by $N^2\le320q^2$ directly. The upper bound on the scaled sum over all omitted shells is consequently
$$
 28\cdot60320\sum_{\substack{q\ge29\\\mathrm{spatial\ momentum\ shells}}}
 q^3(3/8)^q(1+320q^2)<9000
$$
in the common rescaled compact units. The factor 28 covers the clock shift $-1$ in the [original shell estimate][two]. The displayed series is summed exactly by the verifier.

For each spin the verifier divides the following upper bound on $N^2U_\sigma$ by the lower bound on $D_\sigma$. It charges the complete opposite dominant sum at $1+120\cdot12^2/(7/5)^2$ and its part outside the inner cube at the additional price $1+120\cdot28^2/(7/6)^2$. The latter part is bounded by the entire upper sum minus the lower sum through 12, since every mode weight is positive. Add the omitted-shell bound. The ratios $N^2U_\sigma/D_\sigma$ are at most 15352 and 16374 for the compact $+$ and $-$ spins, respectively. Both compact $D_{-\sigma}/D_\sigma$ are less than $8/7$.

The allowed perturbation at most doubles each ratio. Thus $u\le34000/N^2$, $D_{-\sigma}/D_\sigma\le16/7$, and $U_{-\sigma}/D_\sigma\le16\cdot34000/(7N^2)\le1/256$ for $N\ge6000$. It follows that
$$
 s\le e^{-32/(N+6)},\qquad v\le (34000/N^2) N^{12/(N+6)}\le68000/N^2 .
$$
Here $\log2>2/3$ follows by strict convexity of $1/x$ on $[1,2]$. For the last power, $2^{N/12}\ge N$ at all $N\ge96$ by first checking $[96,107]$ and then advancing by 12. Applying $1-e^{-z}\ge z/(1+z)$ at $z=32/(N+6)$ and $64/(N+6)$ gives
$$
 N X_\sigma\ge\frac{32N}{N+70}-\frac{102000}{N}>14,\qquad
 N Y_\sigma\ge\frac{32N}{N+38}-\frac{34000}{N}>26.
$$
The right sides increase on this interval. Equation (1) now gives $2\cdot14\cdot26/(4N^2)=182/N^2$.

The four interacting diagonal estimates at $\beta=4\log N$ remain open. To replay the compact proof, place the two input Python files from the [compact endpoint source][input] in one directory and the [pinned diagonal verifier][donor] beside the four-reading checker.

```sh
python3 -IB check_ward_four_reflected_diagonals.py --source-dir /path/to/compact-input
```

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[reflection]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/physical_ward_secants.md#opposite-orientations-in-one-physical-transfer-measure
[spin]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/afe14cfd98714b2128ecf5cff4926120d0a760da/n1/research/openai_november_reproduction_20261201/majorana_elimination/finite_thermal_negative_ward.md
[two]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1e68fd45eb96902fce4772f75c253419633a9f75/n1/research/openai_november_reproduction_20261201/majorana_elimination/ward_two_clock_diagonal_endpoint.md
[donor]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1e68fd45eb96902fce4772f75c253419633a9f75/n1/research/openai_november_reproduction_20261201/majorana_elimination/check_ward_two_clock_diagonal_endpoint.py
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/d43738025b4c6b7a4e8691e8e89e557bfacc2a07/n1/research/november_b08_ward_sign_20261202
