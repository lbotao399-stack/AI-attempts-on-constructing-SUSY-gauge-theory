# Both running-mass endpoints after all time translations

Issue 149, Wilson–Majorana B08.3, input `cebc68b`. Li Botao, human operator. OpenAI Codex, calculation. Use the original Ward rows on two 48-sweep fields at each period $N=36,45$, with hot and cold initializations at $\beta=4\log N$. The test masses are $m=\pm12/(25\beta)$. At each mass form the separate time averages of $c_i,\tau_i,s_i$, the two spin projections $i=1,2$ of the clover, centered $T$ and centered $S$ rows. The original ordered numerator is $P=s_2\tau_1-s_1\tau_2$ and the denominator is $\widehat\delta=c_1\tau_2-c_2\tau_1$. Each row in the table is normalized by the restricted vacuum. The two histories are independent, so multiplying either tabulated product by the square of that vacuum gives its raw value. The original gluino is antiperiodic in time. [Signed rows](../reviews/running_ward_rows.md) · [Origin-zero mass curve](wide_mass_root.md)

Consider the open chord-$2^{-70}$ neighborhood of each entire gauge and translation orbit, with the positive original Wilson–Majorana weight restricted to that neighborhood. Both histories draw from this law. The following inequalities include the link variation on the neighborhood. The endpoints in the table are strict and in units of $10^{-18}$.

| $N$ | Start | Mass sign | $10^{18}P$ | $10^{18}\widehat\delta$ |
|---:|---|---:|---:|---:|
|36|Cold|−|$(250178,250220)$|$(759141,759191)$|
|36|Cold|+|$(124622,124630)$|$(325667,325675)$|
|36|Hot|−|$(-7309429,-7309228)$|$(-16664732,-16664377)$|
|36|Hot|+|$(-1669099,-1669072)$|$(-2205228,-2205185)$|
|45|Cold|−|$(-14211,-14201)$|$(-48423,-48411)$|
|45|Cold|+|$(-4834,-4832)$|$(-12841,-12839)$|
|45|Hot|−|$(54585,54604)$|$(-518302,-518268)$|
|45|Hot|+|$(15505,15509)$|$(-87218,-87212)$|

In particular the negative-mass numerator at the hot period-45 start reverses sign between time origin zero and the full orbit. Both full-orbit endpoint quotients are negative there. Equal endpoint signs leave the possibility of interior zeros open.

**Orbit and perturbation bounds.** Each generated field is identified by $N$, start, 48 sweeps and seed $30000000+100N+\mathbf1_{\mathrm{hot}}$. The byte-identical executable uses the original 32 static OpenMP streams and cyclically translates the same periodic gauge links after generating all sweeps. The antiperiodic shift of the fermion field transports its seam. The six rows already include a spatially averaged source and summed sinks. Spatial invariance permits the original point source on averaging. The dyadic lower bound on the massless fine kinetic operator is strictly above $1/20$ at both starts, with the same recorded value for every translation of each field. Both test masses satisfy $|m|<9/256$. The [link, source and spin estimates](wide_mass_root.md#original-signed-conditioning-on-an-open-set) therefore give strict positive Pfaffian orientation and a row perturbation at most $2^{27}2^{-70}=2^{-43}$. For every point of the invariant neighborhood its full time-averaged row is within this error of the anchor orbit's mean. Integrate the inequalities under the normalized restricted law; translation invariance identifies that mean with the desired point-time expectation. This argument also holds for any mass-independent gauge and spacetime invariant nonnegative reweighting supported on the stated neighborhood with positive mass. The evidence covers these open restrictions. The unrestricted gauge complement remains to be integrated.

**A threshold for giving extra weight to time origin zero.** Start in the hot period-45 neighborhood of the origin-zero field, with its gauge and spatial translations and its own physical mass-dependent vacuum measure. Apply a uniform time translation with probability $1-\theta$ and retain the anchor origin with probability $\theta$. Use independent choices in the two histories. All translated restrictions have the same vacuum mass at each bare mass. The mixture thus corresponds to a mass-independent weighting of the original measure even when translates overlap. At $\theta=0$ the full translation average is restored.

For each fixed endpoint every row is affine in $\theta$. For either product its quadratic Bernstein representation is
$$
 (1-\theta)^2 f_{00}+\theta(1-\theta)(f_{01}+f_{10})+\theta^2 f_{11},
$$
where index zero denotes a full translation average and index one the anchor. The off-diagonal entries retain which history supplies the differentiated current. The derivative's two endpoint values are $(f_{01}+f_{10})-2f_{00}$ and $2f_{11}-(f_{01}+f_{10})$; their linear interpolation gives the derivative throughout. At negative mass the numerator derivative in units of $10^{-18}$ lies strictly between $-2253044$ and $-394493$. At $\theta=109/1000$ the numerator is positive and at $\theta=110/1000$ it is negative. Thus it has precisely one zero in $\theta$ between those fractions. The positive-mass numerator stays positive and both denominators stay negative over the whole probability interval. The threshold concerns a change of time-origin weights at a fixed mass.

**Replay.** The four original pilot tasks and the 158 other time-origin tasks exited zero. There are 324 certified mass records, 1,296 spin-column residual bounds and 1,944 projected row intervals. The 158-task archive has SHA-256 `42fbf3d7b162c573b2d056ff7bbe371db9b9dcf72bed013a3241718a84b23620`; the cluster worker SHA-256 was `666564e99c42e620709244fcba9b0e262b164ac74dae846fa93f7eabb5feac8d`. The streams record generator keys and kinetic floors. They omit link-buffer hashes. The first replay checks both irrational masses by rational enclosure, matching angular origins and all residuals. The second propagates the open-tube errors and verifies every claimed sign and the threshold by exact arithmetic. [Pilot](ward_running_pilot.xz) · [All remaining origins](ward_running_orbit.xz)

```sh
python3 -B replay_running_rows.py --complete ward_running_pilot.xz ward_running_orbit.xz
python3 -B replay_running_origin_bias.py
```
