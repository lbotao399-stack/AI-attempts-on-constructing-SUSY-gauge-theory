from pathlib import Path
import json
exec(Path('e07_outer_quiet_geometry.py').read_text())
p={
 'native_N':6,'active':sorted(A),'true_marked_plaquette':marked,
 'quiet_real_exterior':sorted(quiet),'busy_real_exterior':sorted(busy),
 'chosen_exterior_tree':sorted(tbmin),'quiet_rooted_residual':sorted(qr),'busy_rooted_residual':sorted(br),
 'unmarked_wilson_plaquettes':[
   {'start':z, 'plane':[a,b], 'physical_ordered_links':word(z,plane(a,b)),
    'orientations':[k for _,k in plane(a,b)],
    'active':sorted(set(word(z,plane(a,b)))&A),'external_legs':sorted(e)}
   for z,a,b,e in Wpl],
 'unmarked_q_plaquettes':qpl,'exterior_B0_magnetic_legs':sorted(Sm),
 'exterior_D4_time2_3_temporal_transports':sorted(Ttrans)
}
Path('e07_outer_anisotropic_ports.json').write_text(json.dumps(p,indent=2)+'\n')
