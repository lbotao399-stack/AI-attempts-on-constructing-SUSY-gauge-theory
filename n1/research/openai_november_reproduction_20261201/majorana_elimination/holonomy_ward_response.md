# First logarithmic response of the original Ward mass

Li Botao, human operator. OpenAI Codex, Wilson–Majorana B08, [Issue 107][issue]. Input [679d9214][input]. In the November QCD source, `Calibration.Transported` starts the marked history at the original vacuum density times the physical marker. The chiral `Roll.paid` reads the marked integral with its own vacuum partition. We use this prescription for the original two spin projections, full clover, one adjoint Majorana field and thermal seam. [QCD definition][qcd] · [Chiral marked reading][su5]

At fixed period $N$, bare mass $m$ and separated time $t=N/3$, the [compact expansion][donor] defines $\ell_N(m)$ by
$$
 \mathfrak m_N(m,g)=\mathfrak m_N^{(0)}(m)
 +\frac{\ell_N(m)}{\log(4/g^2)}+o_N(1/\log(4/g^2))
 \qquad(g\downarrow0).
$$
Here $\mathfrak m_N$ is the original signed Ward numerator divided by the original signed Ward denominator. At $N=36$, $m=-1/2592$, the universal harmonic contribution to this coefficient lies strictly between $24644043/10^{14}$ and $24644044/10^{14}$. The complete coefficient has the numerical quadratures below. On the shrinking critical mass interval the full coefficient admits the analytic limit in [the next calculation](critical_holonomy_response_limit.md).

## Removing the central singularity before quadrature

In [equation (3) of the flat calculation][flat], $W_N$ is the gauge normal density and $P_N(\theta,m)$ the oriented flat Majorana Pfaffian at the four adjoint holonomy angles $\theta$. Multiply $W_N P_N(\theta,m)/P_N(0,m)$ by the difference between the twisted and compact leading rows *before* integrating. The flat Pfaffian is positive throughout the angle cube at the nonzero endpoint mass, by its finite product. The factor common to the exterior integral is $4/|S^3|=2/\pi^2$ in Lebesgue angle measure. Add the separate central contribution $-c_O^{\rm h}/3$ for each row, where $c_O^{\rm h}$ is its compact harmonic part. Differentiate the ratio only after summing these row increments.

For fixed nonzero mass in the cap, set $\theta=r u$ with $|u|=1$. All nonzero central momentum modes have analytic radial continuations. In the exceptional charged gauge mode the numerator is a quadratic clover curl; the denominator equals $r^2/N^2$ times an analytic factor equal to one at zero. After removing $r^2$ the limiting plane covariance is the projection onto $u\wedge u^\perp$. This projection is quadratic in $u$. Under signed coordinate permutations the mean of $u_i u_j$ in the four-coordinate frame is $\delta_{ij}/4$, so each diagonal plane receives $1/2$ per charged color and the other entries vanish. Both charged colors are present. Their sum restores the original compact central row. The sign-reversed directions cancel the linear radial coefficient, since they evaluate the same analytic continuation at opposite radii. Also $r^4 W_N=1+O_N(r^2)$ by the finite momentum product. Thus the group-averaged *subtracted* Cartesian integrand is $O_N(r^{-2})$. Permute the integration argument throughout; the temporal derivative, antiperiodic seam and electric source are fixed. The cube and its spherical center exclusion are invariant, hence this averaging preserves the integral.

For implementation choose the largest absolute angle to have value $r\in[0,\pi]$. Write the four absolute angles as $r(1,y_1,y_2,y_3)$ with $0\le y_i\le1$. The sign sums give 16; there are four choices of the largest coordinate. The scaled Jacobian is $r^3\,dr\,d^3y$. After averaging the 24 permutations, spatial symmetry leaves four readings, one per choice of physical time angle. Individual sign changes preserve the real spin rows: spatial grid reflections and conjugation of the two opposite temporal color phases give these symmetries in the image formula. This gives a bounded, continuous integrand at $r=0$ after including the Jacobian, with value zero. In fact the Jacobian times the group average is real analytic on the closed parameter box at fixed $N$ and nonzero mass in the cap. Near $r=0$ one divides by the nonvanishing factor $1+|y|^2$ from the exceptional gauge eigenvalue. The vacuum and gauge eigenvalues elsewhere have no poles on the real box. The separate radial Taylor cancellations hold identically in $y$. Compactness therefore gives a complex neighborhood of the box for the regularized finite sum, and tensor Gauss quadrature converges geometrically there by polynomial approximation. This argument gives no numerical error certificate at the orders displayed below.

## Spin rows and numerical replay

In the two temporal spins $\sigma=+,-$ the three entries are $p_\sigma$, its centered derivative, and the centered derivative of the electric–full mixed reading $Q_\sigma$. In the existing common units the mass is
$$
 \mathfrak m_N=
 \frac{(\partial p_+)\partial Q_--(\partial p_-)\partial Q_+}
 {-p_+\partial Q_--p_-\partial Q_+}.
$$
For the charged photon let $z=e^{i\theta_0}$ and let $E_g,E_f$ be the positive gauge and gluino temporal energies at the shifted spatial momentum. Relative to the decaying exponentials, the two photon image weights are
$$
 \frac1{1-\bar z e^{-NE_g}},\qquad \frac{z}{1-z e^{-NE_g}} .
$$
In the reflected-spin formula the two fermion weights are
$$
 \frac1{1+z e^{-NE_f}},\qquad \frac{\bar z}{1+\bar z e^{-NE_f}} .
$$
The minus sign of the reverse antiperiodic scalar image has already been included in its spin matrix. At zero charged spatial momentum and noncentral temporal angle, the gauge electric symbol reduces to a trigonometric polynomial supported at time distances at most one; it gives zero here. The remaining neutral mode keeps its periodic value. The [direct Fourier replay](check_holonomy_ward_rows.py) checks the same density and all six rows against the unreduced four-dimensional gamma-matrix contractions, including this temporal-axis case.

For the [compact zero-mode weights](fixed_period_compact_ward_sign.md) $V_+,V_-$, the universal term increments $p_\sigma$ by $(V_\sigma-V_{-\sigma})/9$ and $Q_\sigma$ by $V_\sigma/9$. Apply the same centered differences and the ordinary quotient derivative to these increments. The [directed interval replay](check_holonomy_harmonic_response.py) gives the strict rational bounds above.

The entries below are rounded outputs for $10^9\ell_N(-1/2592)$ using every spatial momentum of the indicated lattice and both image directions. The stiffness limit is taken at each fixed period.

| $N$ | Order 8 | Order 12 | Order 20 |
|---:|---:|---:|---:|
| 36 | 284380.114 | 284380.116 | 284380.116 |
| 39 | 196716.393 | 196716.394 | 196716.394 |
| 42 | 140074.334 | 140074.335 | 140074.335 |
| 45 | 102163.808 | 102163.809 | 102163.809 |

The first correction measured at the lower endpoint points toward a larger Ward mass at the first cutoff. The numerical sign of the whole coefficient, its rigorous harmonic summand, and the sign of the actual interacting numerator at $g^2=1/\log 36$ have different scopes. The last sign is open. At $K=1$ the [finite sign test](running_stiffness_ward_cubature.md) gives a certified interval from three full gauge sums. At the opposite stiffness endpoint, both leading bare rows reduce to [finite signed Haar sums](strong_stiffness_ward_haar.md).

The cluster used 16 independent shards per period and order, with 123200 twist readings per period at order 20. [Slurm job and shard digests](holonomy_ward_quadrature.json). A serial rerun from this directory is

```sh
c++ -O3 -std=c++17 -ffp-contract=off holonomy_ward_rows.cpp -o /tmp/holonomy-ward
python3 -IB check_holonomy_ward_rows.py /tmp/holonomy-ward
python3 -IB integrate_holonomy_ward.py /tmp/holonomy-ward 20 --period 36
python3 -IB check_holonomy_harmonic_response.py
```

Distinct internal OpenAI Codex AI reviewer `transfer_review` checked the center subtraction, temporal phases, color weights, sector Jacobian and harmonic sign, and compared charged rows with a separate direct gamma-matrix sum. The numerical quadrature supplies no B08.3.3 score.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/679d9214e32eb988fa46614ef4f02c9ad04375a2
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L153-L168
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
[flat]: ../../stage45_ordered_physical_ward_20261128/flat_holonomy_finite_part.md
[donor]: ../../stage45_ordered_physical_ward_20261128/fixed_period_compact_ward_log.md
