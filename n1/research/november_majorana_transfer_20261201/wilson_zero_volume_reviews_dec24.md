# Review of the Wilson zero-mass estimates and odd energies

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Task november-majorana-source-pressure-20261201. Wilson–Majorana
C14.2 and C18 at B08.5, D01.2, D02.2 and D10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, author and recorder,
24 December 2026 UTC. Input **8ccfc44cfab8606bac323fd757496a729d72b9a9**.
Each review below is a distinct internal Codex GPT-6 Luna AI
review. No external refereeing or formal verification is claimed.

## 1. Analytic reviews

* /root/wilson_zero_spectral24 accepted the [law and source rows](wilson_zero_volume_target_dec24.md),
  [simultaneous cube test](wilson_zero_volume_cubes_dec24.md),
  [two spectral tails](wilson_zero_volume_spectrum_dec24.md)
  and [all-order exterior sums](wilson_zero_volume_series_dec24.md)
  through **6c86a4e93bd6e328bc7fe93af8041976e9275fd8**.
  The tiny singular-value regime uses the finite number of
  slots. No unrestricted exponential inverse moment is assumed.
* /root/wilson_zero_wind24 accepted the [weighted paths and spin comparison](wilson_zero_volume_propagation_dec24.md)
  at **23d637a6f06af4e69e8b121924f220809314ce06**.
* /root/wilson_zero_patch24 accepted the [joint space and time patch law](wilson_zero_volume_patch_dec24.md)
  and [transport comparisons](wilson_zero_volume_mixed_dec24.md)
  through **0ff800e5d200ea681d57948fd16673fde32bb078**.
  The argument includes the derivative of the conditional
  weight under a line rotation and the prescribed tree geometry.
* /root/wilson_zero_infinite24 accepted the [contact hierarchy](wilson_zero_volume_hierarchy_dec24.md),
  [infinite inverse and conditional law](wilson_zero_volume_infinite_dec24.md),
  [spectral interval estimate](wilson_zero_volume_intervals_dec24.md)
  and [thermodynamic marks](wilson_zero_volume_marks_dec24.md)
  through **1fbe9a6f14d2d71f35ff51196363e6262235ffc8**.
  The apparent factor of three in the clover variance was
  resolved by distinguishing one color variance $\kappa$
  from the mean squared three-color length $3\kappa$.
* /root/wilson_zero_transfer24 accepted the [odd energy estimate](wilson_zero_volume_odd_dec24.md),
  [physical slice algebra](wilson_zero_volume_slice_dec24.md)
  and [thermal reconstruction](wilson_zero_volume_transfer_dec24.md)
  through **58ea15fb8727219730b10e2452f65bfabe8d2521**.
* /root/wilson_zero_sectors24 accepted the [invariant compression](wilson_zero_volume_vacuum_dec24.md),
  [component selection](wilson_zero_volume_sectors_dec24.md)
  and [real-time limit §§1–2](wilson_zero_volume_time_dec24.md)
  through **675a88c6252b62cb89300cec9c327a065a3f7a79**.
* /root/wilson_zero_threshold24 accepted the [signed cylinder comparison §§2–4](wilson_zero_volume_negative_dec24.md)
  and [separated test §3](wilson_zero_volume_time_dec24.md)
  through **675a88c6252b62cb89300cec9c327a065a3f7a79**.
  The negative bare mass interval has a separate upper
  bound on spatial volume and uses an independent time period.

## 2. Integration and scope

At **4cc3760d4ae12f5ef29b4669fe448c40d13b09e5**
/root/wilson_zero_check24 replayed the finite check and
accepted integration at the stated scope, including the
Pfaffian signs, parity comparison and thermal normalization.
/root/wilson_zero_scope24 independently accepted the bounded
contribution at the same pin. Merging main
**dfda4805fb91b771f2c21f259220678b66e77f0b** into the task
branch preserved the reviewed Wilson files.

There is no change to map 1.11.0 or either score. Uniformity
through zero bare mass does not supply the chosen Ward-root
trajectory. The critical induction still needs the full
renormalized source and current family with joint blocking
noise and vacuum ratios. The fixed-spacing law and transfer
use common subsequences. The selected components have joint
Cesàro clustering. Neither uniqueness of the full limit nor
an even-sector gap follows. The odd threshold restricts
the search for a finite physical excitation. It supplies
neither a continuum mass gap nor a supercharge. Issue 270
remains open.

## 3. Finite checks

From this directory with Python 3.14.3 the author ran the
following commands. The first script is pinned above, the
others come from the input main.

| Command | Passing assertions |
|---|---:|
| [python3 -I -B check_wilson_zero_volume_dec24.py](check_wilson_zero_volume_dec24.py) | 62,310 |
| [python3 -I -B check_wilson_subdivision_dec23.py](check_wilson_subdivision_dec23.py) | 150,286 |
| [python3 -I -B check_wilson_clover_dec23.py](check_wilson_clover_dec23.py) | 38,408 |
| [python3 -I -B check_wilson_radial_dec23.py](check_wilson_radial_dec23.py) | 230,598 |
| [python3 -I -B check_wilson_thermal_rows_dec23.py](check_wilson_thermal_rows_dec23.py) | 42,050 |
| [python3 -I -B check_wilson_slice_dec23.py](check_wilson_slice_dec23.py) | 624,899 |
| [python3 -I -B check_wilson_moving_exclusion_dec15.py](check_wilson_moving_exclusion_dec15.py) | 31,336 |

The 42 groups of the first script include a reduced
noncommuting Wilson stencil, exact Pfaffian and inverse
updates, mixed minors, paths, interval cuts and parity
ratios. Its 10,348 series assertions check an elementary
finite inequality. The analytic tail and the uniform
estimates require the proofs in §1.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
