"""Replay the project's lattice calculations in isolated Python processes."""

from pathlib import Path
import subprocess
import sys


if __name__ == "__main__":
    project = Path(__file__).resolve().parent
    calculations = (
        "n1/measure_transport.py",
        "n1/ward_vertices.py",
        "n1/cubic_replay_claude.py",
        "n1/blocked_dirac.py",
        "n1/mixed_ward.py",
        "n1/quartic_ward.py",
        "n1/center_plaquettes.py",
        "n1/joint_bv.py",
        "n1/rigid_susy_qme.py",
        "n1/research/winding_density/verify_windings.py",
        "n1/background_gap.py",
        "n1/joint_one_loop.py",
        "n1/zero_mode_quantum.py",
        "n1/finite_volume_quantum_bv.py",
        "n1/fermion_refinement.py",
        "n1/self_dual_spectrum.py",
        "n1/gluino_gauge_response.py",
        "n1/gauge_spacing.py",
        "n1/physical_gluino_block.py",
        "n1/infrared_gluino_sources.py",
        "n1/physical_dirac_resolvent.py",
        "n1/position_space_index.py",
        "n1/gluino_source_determinant.py",
        "n1/vacuum_gauge_integral.py",
        "n1/weak_coupling_measure.py",
        "n1/research/compact_reflection/uniform_kernel.py",
        "n1/research/compact_reflection/check_separated_pole.py",
        "n1/research/compact_reflection/check_magnetic_zero_mode.py",
        "n1/research/based_one_loop/verify_based_response.py",
        "n1/flat_supercurrent_measure.py",
        "n1/site_mass_contact.py",
        "n1/local_pontryagin_charge.py",
        "n1/local_color_direction.py",
        "n1/massless_partition_bound.py",
        "n1/chiral_pair.py",
        "n1/sector_normalization.py",
        "n1/sector_mass_matching.py",
        "n1/supercurrent_channels.py",
        "n1/supercurrent_link_variation.py",
        "n1/supercurrent_local_spectrum.py",
        "n1/temporal_current.py",
        "n1/gluino_kernel_tails.py",
        "n1/flat_gluino_spectrum.py",
        "n1/inversion_gluino_modes.py",
        "n1/localized_gluino_spectrum.py",
        "n1/center_axial_response.py",
        "n1/twisted_small_volume.py",
        "n1/sampling_spectrum.py",
        "n1/separated_gluino_spectrum.py",
        "n1/separated_spin_curvature.py",
        "n1/time_slab_propagator.py",
        "n1/holonomy.py",
        "n1/su5_scalar_channels.py",
        "mssm/invariants.py",
        "mssm/higgs_mass.py",
        "n4/ward.py",
        "n4/exact_q_regulator.py",
        "n4/auxiliary_shift.py",
    )
    for calculation in calculations:
        print(f"\n{calculation}", flush=True)
        subprocess.run([sys.executable, "-I", "-B", str(project / calculation)], check=True)
    print(f"\n{len(calculations)} calculations passed.")
