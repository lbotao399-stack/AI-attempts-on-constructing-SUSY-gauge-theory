"""Build the interval Rayleigh reader against the physical-period Wilson sources."""
import argparse
import os
from pathlib import Path
import subprocess

source = Path(__file__).resolve().parent
revision = '375d6163f41b28920b69e719b300b5aaa38eb3a5'
directory = 'n1/research/cliff40_20261126/15/b08_center_ward_20261128'
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('build', type=Path, help='new build directory')
parser.add_argument('--libdir', type=Path, help='directory with LAPACK and BLAS')
args = parser.parse_args()
build = args.build.resolve()
build.mkdir(parents=True, exist_ok=False)
(build/'physical_period').mkdir()
for name in ('wilson_lattice.hpp', *('physical_period/'+f for f in
             ('ward.cpp','certify.hpp','link_update.hpp','neumann_columns.hpp','projected_planes.hpp',
              'sea_trace.hpp','spatial_gap.hpp','temporal_columns.hpp'))):
    content = subprocess.check_output(['git','show',f'{revision}:{directory}/{name}'],cwd=source)
    if name == 'physical_period/certify.hpp':
        marker = b'public:\n    Certificate()=default;'
        assert content.count(marker)==1
        content = content.replace(marker, b'public:\n'+(source/'heavy_patch_trial.hpp').read_bytes()
                                  +b'\n    Certificate()=default;')
    (build/name).write_bytes(content)
libs = ['-llapack','-lblas']
if args.libdir:
    libs = ['-L'+str(args.libdir.resolve()),'-Wl,-rpath,'+str(args.libdir.resolve()),*libs]
subprocess.run([os.environ.get('CXX','g++'),'-O3','-ffp-contract=off','-fno-fast-math','-std=c++17',
                '-fopenmp','-I'+str(build),str(source/'heavy_patch_trial.cpp'),*libs,'-o',str(build/'spectra')],
               check=True)
